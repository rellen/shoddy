defmodule Shoddy.StringsTest do
  use ExUnit.Case, async: true

  import Shoddy.Strings

  doctest Shoddy.Strings

  describe "is_non_empty_string/1" do
    test "accepts a string that contains at least one byte" do
      assert is_non_empty_string("a")
      assert is_non_empty_string("Ada Lovelace")
      assert is_non_empty_string("ü")
    end

    test "rejects nil and the empty string" do
      refute is_non_empty_string(nil)
      refute is_non_empty_string("")
    end

    test "accepts a string that contains only whitespace, because it does not trim the string" do
      assert is_non_empty_string(" ")
      assert is_non_empty_string("\n\t")
    end

    test "accepts a binary that is not valid UTF-8, the encoding of a string" do
      assert is_non_empty_string(<<255>>)
    end

    test "rejects a value that is not a binary" do
      refute is_non_empty_string(false)
      refute is_non_empty_string(:ada)
      refute is_non_empty_string(~c"Ada")
      refute is_non_empty_string(0)
      refute is_non_empty_string(["Ada"])
    end

    test "rejects a bitstring that is not a binary" do
      refute is_non_empty_string(<<1::3>>)
    end

    test "operates in a guard clause" do
      classify = fn
        x when is_non_empty_string(x) -> :string
        _x -> :blank
      end

      assert classify.("Ada") == :string
      assert classify.("") == :blank
      assert classify.(nil) == :blank
    end

    test "operates as a capture for Enum.filter/2" do
      assert Enum.filter(["Ada", "", nil, " "], &is_non_empty_string/1) == ["Ada", " "]
    end
  end

  describe "presence/1" do
    test "returns nil for the empty string and for nil" do
      assert presence("") == nil
      assert presence(nil) == nil
    end

    test "returns a string that is not empty with no change" do
      assert presence("Ada") == "Ada"
      assert presence(<<255>>) == <<255>>
    end

    test "returns a string that contains only whitespace with no change" do
      assert presence(" ") == " "
      assert presence("\n\t") == "\n\t"
    end

    test "returns false and each other value that is not a string with no change" do
      assert presence(false) == false
      assert presence(0) == 0
      assert presence([]) == []
      assert presence(~c"") == []
      assert presence(%{}) == %{}
    end
  end

  describe "join_present/3" do
    test "joins the parts that are not nil and not an empty string, in the order of the list" do
      assert join_present(["a", nil, "", "b", "c"], "-") == "a-b-c"
      assert join_present([nil, "a", ""], ", ") == "a"
    end

    test "keeps a part that contains only whitespace" do
      assert join_present(["a", " ", "b"], ",") == "a, ,b"
    end

    test "returns an empty string by default if no part is present" do
      assert join_present([nil, ""], ", ") == ""
      assert join_present([], ", ") == ""
    end

    test "returns the default if no part is present, and ignores it otherwise" do
      assert join_present([nil, ""], ", ", default: "none") == "none"
      assert join_present([], ", ", default: nil) == nil
      assert join_present(["a"], ", ", default: "none") == "a"
    end

    test "accepts an empty separator" do
      assert join_present(["a", nil, "b"], "") == "ab"
    end

    test "raises ArgumentError for a part that is not a string or nil, also after a present part" do
      for parts <- [[1], ["a", :b], [false], ["a", ["b"]], [nil, 1.5]] do
        assert_raise ArgumentError, ~r/each part must be a string or nil, got: /, fn -> join_present(parts, ", ") end
      end
    end

    test "raises ArgumentError for an unknown option, also if a part is present" do
      assert_raise ArgumentError, fn -> join_present(["a"], ", ", defualt: "x") end
    end

    test "raises FunctionClauseError from join_present/3 itself for an argument of the wrong type" do
      for args <- [["a", ", ", []], [nil, ", ", []], [["a"], :comma, []], [["a"], nil, []], [["a"], ", ", :default]] do
        error = assert_raise FunctionClauseError, fn -> apply(&join_present/3, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :join_present}
      end
    end
  end

  describe "truncate/3" do
    test "returns a string of max graphemes or fewer with no change" do
      assert truncate("abc", 3) == "abc"
      assert truncate("", 0, omission: "") == ""
      assert truncate("abc", 3, omission: "...") == "abc"
    end

    test "puts the omission at the end, and keeps the length at max" do
      assert truncate("abcdef", 4) == "abc…"
      assert truncate("abcdef", 5, omission: "..") == "abc.."
      assert String.length(truncate("abcdef", 4)) == 4
    end

    test "returns only the omission if it has max graphemes" do
      assert truncate("abcdef", 3, omission: "...") == "..."
    end

    test "returns an empty string for max 0 and an empty omission" do
      assert truncate("abc", 0, omission: "") == ""
    end

    test "never cuts a grapheme of more than one code point" do
      family = "\u{1F468}\u200D\u{1F469}\u200D\u{1F467}"
      accent = "e\u0301"

      assert truncate(family <> family <> family, 2) == family <> "…"
      assert truncate(accent <> accent <> accent, 2) == accent <> "…"
    end

    test "returns fewer than max graphemes if the omission joins with the last grapheme" do
      sign = "\u0600"

      assert truncate("a" <> sign <> "\nbcd", 3) == "a" <> sign <> "…"
      assert String.length(sign <> "…") == 1
    end

    test "raises ArgumentError for an omission that is longer than max, also for a string that fits" do
      message = ~S(the :omission option "..." is longer than the maximum length 2)
      assert_raise ArgumentError, message, fn -> truncate("a", 2, omission: "...") end
      assert_raise ArgumentError, ~r/longer than the maximum length 0/, fn -> truncate("", 0) end
      assert_raise ArgumentError, fn -> truncate("abc", 0) end
    end

    test "raises ArgumentError for an unknown option and for an omission that is not a string" do
      assert_raise ArgumentError, fn -> truncate("abc", 2, ellipsis: "") end
      assert_raise ArgumentError, ~r/expected a string/, fn -> truncate("abc", 2, omission: nil) end
    end

    test "raises FunctionClauseError from truncate/3 itself for an argument of the wrong type" do
      for args <- [["abc", -1, []], [nil, 3, []], ["abc", 2.0, []], ["abc", 2, :omission]] do
        error = assert_raise FunctionClauseError, fn -> apply(&truncate/3, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :truncate}
      end
    end
  end

  describe "blank?/1" do
    test "returns true for nil, the empty string and whitespace" do
      assert blank?(nil)
      assert blank?("")
      assert blank?("  \t\r\n")
      assert blank?("\u00A0\u2003")
    end

    test "returns false for a string with another character" do
      refute blank?(" a ")
      refute blank?("0")
    end

    test "raises FunctionClauseError for a value that is not nil or a string" do
      for value <- [false, 0, [], :a] do
        error = assert_raise FunctionClauseError, fn -> apply(&blank?/1, [value]) end
        assert {error.module, error.function} == {Shoddy.Strings, :blank?}
      end
    end
  end

  describe "non_blank/1" do
    test "returns a string that is not blank with no change" do
      assert non_blank("Ada") == "Ada"
      assert non_blank(" Biscuit ") == " Biscuit "
      assert non_blank("0") == "0"
    end

    test "returns nil for nil, the empty string and whitespace" do
      assert non_blank(nil) == nil
      assert non_blank("") == nil
      assert non_blank("  \t\r\n") == nil
      assert non_blank("\u00A0\u2003") == nil
    end

    test "returns nil for each value that is not a string" do
      for value <- [["a list"], %{"a" => 1}, false, 0, :a, %URI{}] do
        assert non_blank(value) == nil
      end
    end

    test "agrees with blank?/1 for each string" do
      for value <- ["", " ", "a", " a "] do
        assert is_nil(non_blank(value)) == blank?(value)
      end
    end
  end

  describe "split_trim/2" do
    test "splits at the default separator, trims each value and removes each empty value" do
      assert split_trim(" a ,, b , ") == ["a", "b"]
      assert split_trim(" , ") == []
    end

    test "accepts another separator and a list of separators" do
      assert split_trim("a | b", "|") == ["a", "b"]
      assert split_trim("a;b,c", [";", ","]) == ["a", "b", "c"]
    end

    test "keeps the spaces inside a value" do
      assert split_trim("Ada Lovelace, Grace Hopper") == ["Ada Lovelace", "Grace Hopper"]
    end

    for separator <- ["", [], [",", ""], [",", :semicolon]] do
      test "raises ArgumentError for the separator #{inspect(separator)}" do
        message =
          "invalid separator: expected a non-empty string or a non-empty list of non-empty strings, " <>
            "got: #{inspect(unquote(separator))}"

        assert_raise ArgumentError, message, fn -> split_trim("a,b", unquote(separator)) end
      end
    end

    test "raises FunctionClauseError from split_trim/2 itself for an argument of the wrong type" do
      for args <- [[nil, ","], ["a", :comma]] do
        error = assert_raise FunctionClauseError, fn -> apply(&split_trim/2, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :split_trim}
      end
    end
  end

  describe "truncate_bytes/2" do
    test "returns a string of max_bytes bytes or fewer with no change" do
      assert truncate_bytes("abc", 3) == "abc"
      assert truncate_bytes("", 0) == ""
    end

    test "returns an empty string for 0 bytes" do
      assert truncate_bytes("abc", 0) == ""
    end

    test "never cuts a grapheme of more than one code point" do
      family = "\u{1F468}\u200D\u{1F469}\u200D\u{1F467}"

      assert truncate_bytes(family <> "a", byte_size(family) - 1) == ""
      assert truncate_bytes(family <> "a", byte_size(family)) == family
      assert truncate_bytes("e\u0301x", 2) == ""
    end

    test "raises FunctionClauseError from truncate_bytes/2 itself for an argument of the wrong type" do
      for args <- [["abc", -1], [nil, 3], ["abc", 2.0]] do
        error = assert_raise FunctionClauseError, fn -> apply(&truncate_bytes/2, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :truncate_bytes}
      end
    end
  end

  describe "mask/2" do
    test "keeps the length in graphemes" do
      assert mask("héllo wörld", keep_last: 2) == "*********ld"
    end

    test "shows the start and the end" do
      assert mask("abcdefgh", keep_first: 2, keep_last: 2) == "ab****gh"
      assert mask("abcdefgh", keep_last: 0) == "********"
    end

    test "hides each grapheme if a visible grapheme would join with a hidden grapheme" do
      assert mask("abcde\n\u0301fghij", keep_last: 6) == String.duplicate("*", 12)
    end

    test "hides each grapheme if the visible parts are more than half of the string" do
      assert mask("abcde") == "*****"
      assert mask("abcdefgh") == "****efgh"
      assert mask("abcdefg", keep_first: 2, keep_last: 2) == "*******"
      assert mask("abcd", keep_first: 2, keep_last: 2) == "****"
      assert mask("ab", keep_first: 5) == "**"
      assert mask("") == ""
    end

    test "uses another string for each hidden grapheme" do
      assert mask("abcdef", keep_last: 2, char: "•") == "••••ef"
    end

    test "raises ArgumentError for a wrong option" do
      assert_raise ArgumentError, fn -> mask("a", show: 1) end
      message = "invalid value for :keep_last option: expected a non-negative integer, got: -1"
      assert_raise ArgumentError, message, fn -> mask("a", keep_last: -1) end
      assert_raise ArgumentError, ~r/non-negative integer/, fn -> mask("a", keep_first: 1.0) end
      assert_raise ArgumentError, ~r/expected one grapheme/, fn -> mask("a", char: ?*) end
      assert_raise ArgumentError, ~r/one grapheme/, fn -> mask("abcdef", char: "") end
      assert_raise ArgumentError, ~r/one grapheme/, fn -> mask("abcdef", char: "**") end

      for char <- ["\u0301", "\u200d", "\u{1F1FA}"] do
        assert_raise ArgumentError, ~r/separate from a copy of itself/, fn -> mask("abcdefghij", char: char) end
      end
    end

    test "raises FunctionClauseError from mask/2 itself for an argument of the wrong type" do
      for args <- [[nil, []], ["a", :keep_last]] do
        error = assert_raise FunctionClauseError, fn -> apply(&mask/2, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :mask}
      end
    end
  end

  describe "ensure_prefix/2" do
    test "adds the prefix only if it is absent, and accepts an empty prefix" do
      assert ensure_prefix("a", "#") == "#a"
      assert ensure_prefix("#a", "#") == "#a"
      assert ensure_prefix("a", "") == "a"
      assert ensure_prefix("", "#") == "#"
    end

    test "raises FunctionClauseError from ensure_prefix/2 itself for a value that is not a string" do
      for args <- [[nil, "#"], ["a", nil]] do
        error = assert_raise FunctionClauseError, fn -> apply(&ensure_prefix/2, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :ensure_prefix}
      end
    end
  end

  describe "ensure_suffix/2" do
    test "adds the suffix only if it is absent, and accepts an empty suffix" do
      assert ensure_suffix("a", "/") == "a/"
      assert ensure_suffix("a/", "/") == "a/"
      assert ensure_suffix("a", "") == "a"
      assert ensure_suffix("", "/") == "/"
    end

    test "raises FunctionClauseError from ensure_suffix/2 itself for a value that is not a string" do
      for args <- [[nil, "/"], ["a", nil]] do
        error = assert_raise FunctionClauseError, fn -> apply(&ensure_suffix/2, args) end
        assert {error.module, error.function} == {Shoddy.Strings, :ensure_suffix}
      end
    end
  end

  describe "upcase_first/1" do
    test "changes the first grapheme to upper case, and keeps the rest with no change" do
      assert upcase_first("the API key") == "The API key"
      assert upcase_first("a") == "A"
      assert upcase_first("élan Vital") == "Élan Vital"
      assert upcase_first("API key") == "API key"
    end

    test "returns an empty string for an empty string" do
      assert upcase_first("") == ""
    end

    test "returns a string with no change if the first grapheme has no upper case form" do
      assert upcase_first("1 key") == "1 key"
      assert upcase_first(" key") == " key"
      assert upcase_first(<<255, ?a>>) == <<255, ?a>>
    end

    test "changes a first grapheme of more than one code point" do
      assert upcase_first("éte") == "Éte"
    end

    test "returns a longer string if the upper case form has more than one letter" do
      assert upcase_first("ßa") == "SSa"
    end

    test "raises FunctionClauseError from upcase_first/1 itself for a value that is not a string" do
      for value <- [nil, :key, ~c"key", 1] do
        error = assert_raise FunctionClauseError, fn -> apply(&upcase_first/1, [value]) end
        assert {error.module, error.function} == {Shoddy.Strings, :upcase_first}
      end
    end
  end
end
