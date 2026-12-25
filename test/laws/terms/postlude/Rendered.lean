module

public import Shapes
public import Erlang.program

@[expose] public section

namespace Shapes

open Lynx Elixir.Shoddy Erlang.program

/-- The term of a binary with these bytes. -/
abbrev B (bytes : List UInt8) : Term :=
  .bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)

abbrev D (depth : Nat) : Dispatcher := Dispatcher.ofTable fun_table depth

theorem not_atom {t : Term} (other : ∀ name, t ≠ .atom name) :
    Erlang.erlang.«is_atom/1» t = .ok (.atom "false") := by
  cases t <;> first | rfl | exact absurd rfl (other _)

/-- The term matches the pattern `%_{__exception__: true}`. -/
def Exceptional (t : Term) : Prop :=
  ∃ name, Term.getMapKeys [.atom "__exception__", .atom "__struct__"] t = [.atom "true", .atom name]

theorem data_list (depth : Nat) (t : Term) (data : TermsLawsTest.«exceptions?/1» t = .ok (.atom "false")) :
    Terms.«exceptions?/1» (D depth) t = .ok (.atom "false") := by
  have differ : Erlang.erlang.«==/2» (.atom "false") (.atom "true") = .ok (.atom "false") := by
    simp [Erlang.erlang.«==/2»]
  have parts : Terms.«proper_list?/1» t = .ok (.atom "false") ∨ Terms.«proper_list?/1» t = .ok (.atom "true") ∧
      Elixir.Enum.«predicate_list/3» (D depth) t (.atom "true")
        (.function false "Elixir.Shoddy.Terms" "-exceptions?/1-fun-0-" 1 #[]) = .ok (.atom "false") := by
    induction t using Term.induct with
    | cons head tail _ ih =>
      rw [Terms.«proper_list?/1», Elixir.Enum.«predicate_list/3»]
      simp only [«Elixir.Shoddy.Terms:-exceptions?/1-fun-0-/1».pure]
      by_cases exceptional : Exceptional head
      · obtain ⟨name, found⟩ := exceptional
        rw [TermsLawsTest.«exceptions?/1».eq_def] at data
        simp only [found, Erlang.erlang.«is_atom/1», Except.guard_eq, Except.tryWith] at data
        simpa [Terms.«-exceptions?/1-fun-0-/1», found, Erlang.erlang.«is_atom/1»] using ih data
      · have no : Terms.«-exceptions?/1-fun-0-/1» head = .ok (.atom "false") := by
          unfold Terms.«-exceptions?/1-fun-0-/1»
          dsimp only
          split
          · rename_i found
            rw [not_atom fun name same => exceptional ⟨name, by rw [found, same]⟩]
            rfl
          · rfl
        have ends : ∀ t, Terms.«proper_list?/1» t = .ok (.atom "false") ∨ Terms.«proper_list?/1» t = .ok (.atom "true") := by
          intro t
          induction t using Term.induct with
          | cons _ _ _ ih => rw [Terms.«proper_list?/1»]; exact ih
          | nil => exact .inr rfl
          | _ => exact .inl rfl
        rcases ends tail with proper | proper <;> simp [proper, no, differ, Erlang.erlang.«not/1»]
    | nil => simp [TermsLawsTest.«exceptions?/1»] at data
    | _ => exact .inl rfl
  unfold Terms.«exceptions?/1» Elixir.Enum.«all?/2»
  rcases parts with improper | ⟨proper, all⟩
  · simp [improper]
  · have list : Erlang.erlang.«is_list/1» t = .ok (.atom "true") := by
      cases t <;> first | rfl | (simp [Terms.«proper_list?/1»] at proper)
    simp [proper, all, list]

theorem plain_map {t : Term} (plain : TermsLawsTest.«named?/1» t = .ok (.atom "false")) (name : String) :
    Term.getMapKeys [.atom "__struct__"] t ≠ [.atom name] := by
  intro found
  simp [TermsLawsTest.«named?/1», found] at plain

theorem two_keys {t a b x y : Term} (found : Term.getMapKeys [a, b] t = [x, y]) :
    Term.getMapKeys [a] t = [x] ∧ Term.getMapKeys [b] t = [y] := by
  cases t <;> simp only [Term.getMapKeys] at found ⊢ <;> try contradiction
  rename_i entries
  simp only [List.mapM_cons, List.mapM_nil] at found ⊢
  generalize (entries.find? _).map Prod.snd = first at found ⊢
  generalize (entries.find? _).map Prod.snd = second at found ⊢
  cases first <;> cases second <;> simp_all [Pure.pure, Bind.bind]

theorem size_text (n : Nat) : Elixir.String.Chars.«to_string/1» (.integer n) = .ok (B (digits n)) := by
  simp [Elixir.String.Chars.«to_string/1», Elixir.String.Chars.«impl_for!/1», Elixir.String.Chars.«impl_for/1»,
    Elixir.String.Chars.Integer.«to_string/1», Erlang.erlang.«integer_to_binary/1», digits]

/-- The segments that Lynx makes for the fixed bytes of a text. -/
theorem segments :
    Term.Bitstring.integerSegment (.integer 1835102248) (.integer 32) 1 false = .ok (B [109, 97, 112, 40]) ∧
    Term.Bitstring.integerSegment (.integer 128047746147624) (.integer 48) 1 false =
      .ok (B [116, 117, 112, 108, 101, 40]) ∧
    Term.Bitstring.integerSegment (.integer 41) (.integer 8) 1 false = .ok (B [41]) ∧
    Term.Bitstring.integerSegment (.integer 123) (.integer 8) 1 false = .ok (B [123]) ∧
    Term.Bitstring.integerSegment (.integer 125) (.integer 8) 1 false = .ok (B [125]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rfl

theorem shape_map (d : Dispatcher) (entries : List (Term × Term)) (fields : Term) (levels : Int)
    (plain : TermsLawsTest.«named?/1» (.map entries) = .ok (.atom "false")) (n : Nat)
    (size : Erlang.erlang.«map_size/1» (.map entries) = .ok (.integer n)) :
    Terms.«shape/3» d (.map entries) fields (.integer levels) = .ok (B (Form.map n).text) := by
  have one {name : Term} (found : Term.getMapKeys [.atom "__struct__"] (.map entries) = [name]) :
      Erlang.erlang.«is_atom/1» name = .ok (.atom "false") :=
    not_atom fun text same => plain_map plain text (by rw [found, same])
  have two {mark name : Term}
      (found : Term.getMapKeys [.atom "__exception__", .atom "__struct__"] (.map entries) = [mark, name]) :
      Erlang.erlang.«is_atom/1» name = .ok (.atom "false") :=
    one (two_keys found).2
  have not_list : Erlang.erlang.«is_list/1» (.map entries) = .ok (.atom "false") := rfl
  rw [Terms.«shape/3».eq_def]
  simp only [Erlang.erlang.«is_port/1», Lynx.Except.guard_ok, not_list]
  dsimp only [Term.false]
  repeat' split
  all_goals first
    | exact absurd ‹Term.atom "false" = .atom "true"› (by simp)
    | exact absurd (two_keys ‹Term.getMapKeys [_, _] _ = [_, _]›).1 (plain_map plain _)
    | (try cases ‹[_, _] = [_, _]›
       try have second := two ‹_›
       try have first := one ‹_›
       simp [*, size_text, segments, Term.Bitstring.binarySegment_aligned, Except.bind, Form.text,
         Term.Bitstring.append_bytes])

theorem shape_tuple (d : Dispatcher) (parts : Array Term) (fields : Term) :
    Terms.«shape/3» d (.tuple parts) fields (.integer 0) = .ok (B (Form.tuple parts.size).text) := by
  rw [Terms.«shape/3».eq_def]
  simp [Erlang.erlang.«tuple_size/1», size_text, segments, Term.Bitstring.binarySegment_aligned, Except.bind, Form.text,
    Term.Bitstring.append_bytes, Term.getMapKeys, Erlang.erlang.«is_list/1», Erlang.erlang.«is_tuple/1»]

/-- The call of `shape/3` for one part of a tuple. -/
abbrev part (fields : Term) (levels : Int) : Term :=
  .function false "Elixir.Shoddy.Terms" "-shape/3-fun-0-" 1 #[fields, .integer levels]

theorem shape_parts (d : Dispatcher) (parts : Array Term) (fields : Term) (levels : Nat) (text : List UInt8)
    (made : Elixir.Enum.«map_join/3» d (.list parts.toList) (B [44, 32]) (part fields (levels + 1)) = .ok (B text)) :
    Terms.«shape/3» d (.tuple parts) fields (.integer (levels + 1)) = .ok (B (123 :: (text ++ [125]))) := by
  rw [Terms.«shape/3».eq_def]
  have positive : 0 < (levels : Int) + 1 := by omega
  simp [Term.getMapKeys, Erlang.erlang.«is_list/1», Erlang.erlang.«is_tuple/1», Erlang.erlang.«tuple_to_list/1», positive]
  rw [made]
  split
  · rename_i none
    simp at none
    omega
  · simp [segments, Term.Bitstring.binarySegment_aligned, Except.bind, Term.Bitstring.append_bytes]

theorem shape_list (depth : Nat) (head tail fields : Term) (levels : Term)
    (data : TermsLawsTest.«exceptions?/1» (.cons head tail) = .ok (.atom "false")) :
    Terms.«shape/3» (D depth) (.cons head tail) fields levels = .ok (B Kind.list.text) := by
  rw [Terms.«shape/3».eq_def]
  simp [data_list depth _ data, Erlang.erlang.«is_list/1», Kind.text]

/-- The function `form/2` returns the term of a form, and `shape/3` returns the text of that form. -/
def Reads (levels : Nat) (t : Term) : Prop :=
  ∀ made, TermsLawsTest.«form/2» t (.integer levels) = .ok made →
    ∃ form : Form, made = form.term ∧ ∀ depth fields, 2 * levels ≤ depth →
      Terms.«shape/3» (D depth) t fields (.integer levels) = .ok (B form.text)

theorem bytes_append (a b : Array UInt8) : (⟨a⟩ : ByteArray) ++ ⟨b⟩ = ⟨a ++ b⟩ :=
  ByteArray.ext ByteArray.data_append

theorem joined_parts (levels : Nat) (parts : List Term) (each : ∀ t ∈ parts, Reads levels t) (made : Term)
    (formed : TermsLawsTest.«forms/2» (.list parts) (.integer levels) = .ok made) :
    ∃ forms : List Form, made = terms forms ∧ ∀ depth fields, 2 * (levels + 1) ≤ depth →
      ∃ io, Elixir.Enum.«map_intersperse_list/3» (D depth) (.list parts) (B [44, 32])
          (.function false "Elixir.Enum" "-map_join/3-fun-0-" 1 #[part fields (levels + 1)]) = .ok io ∧
        Conversions.iodataBytes io = some ⟨(joined forms).toArray⟩ := by
  induction parts generalizing made with
  | nil =>
    rw [Term.list_nil, TermsLawsTest.«forms/2».eq_def] at formed
    cases formed
    exact ⟨[], rfl, fun _ _ _ => ⟨.nil, rfl, rfl⟩⟩
  | cons first rest ih =>
    rw [Term.list_cons, TermsLawsTest.«forms/2».eq_def] at formed
    simp only [Lynx.Except.bind_eq_ok] at formed
    obtain ⟨head, formed_head, tail, formed_tail, built⟩ := formed
    cases built
    obtain ⟨form, rfl, shown⟩ := each first List.mem_cons_self head formed_head
    obtain ⟨forms, rfl, shown_rest⟩ := ih (fun t member => each t (List.mem_cons_of_mem _ member)) tail formed_tail
    refine ⟨form :: forms, rfl, fun depth fields deep => ?_⟩
    obtain ⟨depth, rfl⟩ : ∃ k, depth = k + 2 := ⟨depth - 2, by omega⟩
    have called : (D (depth + 2)).pure (.function false "Elixir.Enum" "-map_join/3-fun-0-" 1 #[part fields (levels + 1)])
        #[first] = .ok (B form.text) := by
      simp [Elixir.Enum.«-map_join/3-fun-0-/2», Terms.«-shape/3-fun-0-/3», shown depth fields (by omega)]
    obtain ⟨io, made_rest, bytes⟩ := shown_rest (depth + 2) fields deep
    cases rest with
    | nil =>
      have none : forms = [] := by
        cases forms with
        | nil => rfl
        | cons => simp [TermsLawsTest.«forms/2», terms] at formed_tail
      subst none
      refine ⟨.cons (B form.text) .nil, ?_, by simp [Conversions.iodataBytes, joined, after, bytes_append]⟩
      simp [Elixir.Enum.«map_intersperse_list/3», called]
    | cons second rest =>
      refine ⟨.cons (B form.text) (.cons (B [44, 32]) io), ?_, ?_⟩
      · rw [Term.list_cons, Elixir.Enum.«map_intersperse_list/3».eq_def]
        simp only [called, made_rest, Lynx.Except.ok_bind]
        rfl
      · cases forms with
        | nil =>
          rw [Term.list_cons, TermsLawsTest.«forms/2».eq_def] at formed_tail
          simp [Lynx.Except.bind_eq_ok, terms] at formed_tail
        | cons next forms =>
          simp [Conversions.iodataBytes, bytes, joined, after, bytes_append]

theorem reads (t : Term) : ∀ levels, Reads levels t := by
  induction t using Term.induct with
  | tuple parts ih =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    cases levels with
    | zero =>
      simp [Erlang.erlang.«tuple_size/1»] at formed
      exact ⟨.tuple parts.size, formed.symm, fun depth fields _ => shape_tuple _ parts fields⟩
    | succ levels =>
      have nonzero : (levels : Int) + 1 ≠ 0 := by omega
      simp [Erlang.erlang.«is_list/1», Erlang.erlang.«tuple_to_list/1»] at formed
      split at formed
      · contradiction
      · rename_i zero
        simp at zero
        exact absurd zero nonzero
      · rename_i same _
        cases same
        simp at formed
        obtain ⟨forms, rfl, shown⟩ := joined_parts levels parts.toList
          (fun t member => ih t (by simpa using member) levels) made formed
        refine ⟨.parts forms, rfl, fun depth fields deep => ?_⟩
        obtain ⟨io, joins, bytes⟩ := shown depth fields (by omega)
        have list : Erlang.erlang.«is_list/1» (.list parts.toList) = .ok (.atom "true") := by
          cases parts.toList <;> rfl
        apply shape_parts
        simp [Elixir.Enum.«map_join/3», Elixir.Enum.«map_intersperse/3», list, joins, Erlang.erlang.«iolist_to_binary/1», bytes]
      · contradiction
  | nil =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    cases formed
    exact ⟨.word .empty_list, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
  | cons head tail =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    simp [Erlang.erlang.«is_list/1», Lynx.Except.bind_eq_ok] at formed
    obtain ⟨value, data, formed⟩ := formed
    split at formed <;> cases formed
    exact ⟨.word .list, rfl, fun depth fields _ => shape_list depth head tail fields _ data⟩
  | map entries =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    simp [Erlang.erlang.«is_list/1», Lynx.Except.bind_eq_ok] at formed
    obtain ⟨value, plain, formed⟩ := formed
    split at formed <;> cases formed
    exact ⟨.map _, rfl, fun depth fields _ => shape_map _ entries fields _ plain _ rfl⟩
  | bitstring bytes last valid =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    by_cases whole : last = 0
    · subst whole
      cases formed
      exact ⟨.word .binary, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
    · simp at formed
      exact ⟨.word .bitstring, formed.symm, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; simp [Form.text, Kind.text]⟩
  | integer | float | pid | reference | function =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    cases formed
    first
      | exact ⟨.word .integer, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
      | exact ⟨.word .float, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
      | exact ⟨.word .pid, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
      | exact ⟨.word .reference, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
      | exact ⟨.word .function, rfl, fun _ _ _ => by rw [Terms.«shape/3».eq_def]; rfl⟩
  | atom name =>
    intro levels made formed
    rw [TermsLawsTest.«form/2».eq_def] at formed
    cases formed

theorem has_form {t options : Term} {levels : Nat} (depth : TermsLawsTest.«depth/1» options = .ok (.integer levels))
    (some_form : TermsLawsTest.«has_form?/2» t options = .ok (.atom "true")) :
    ∃ form : Form, TermsLawsTest.«form/2» t (.integer levels) = .ok form.term ∧ ∀ depth fields, 2 * levels ≤ depth →
      Terms.«shape/3» (D depth) t fields (.integer levels) = .ok (B form.text) := by
  simp only [TermsLawsTest.«has_form?/2», depth, Lynx.Except.ok_bind, Lynx.Except.bind_eq_ok] at some_form
  obtain ⟨made, formed, -⟩ := some_form
  obtain ⟨form, rfl, shown⟩ := reads t levels made formed
  exact ⟨form, formed, shown⟩

theorem levels_valid {t : Term} (valid : TermsLawsTest.«levels?/1» t = .ok (.atom "true")) :
    ∃ levels : Nat, t = .integer levels ∧ Terms.«depth!/1» t = .ok t := by
  simp only [TermsLawsTest.«levels?/1», Lynx.Except.andAlso_eq_true] at valid
  obtain ⟨number, positive⟩ := valid
  cases t <;> simp at number positive
  obtain ⟨levels, rfl⟩ := Int.eq_ofNat_of_zero_le positive
  exact ⟨levels, rfl, by simp [Terms.«depth!/1»]⟩

theorem fields_valid {d : Dispatcher} {t : Term} (valid : TermsLawsTest.«atoms?/1» d t = .ok (.atom "true")) :
    Terms.«fields!/1» d t = .ok t := by
  simp only [TermsLawsTest.«atoms?/1», Lynx.Except.andAlso_eq_true] at valid
  simp [Terms.«fields!/1», valid]

theorem default_fields (depth : Nat) :
    TermsLawsTest.«atoms?/1» (D depth) (.list [.atom "reason"]) = .ok (.atom "true") := by
  simp [TermsLawsTest.«atoms?/1», Elixir.Enum.«all?/2», Elixir.Enum.«predicate_list/3»,
    TermsLawsTest.«erlang:is_atom/1», Erlang.erlang.«==/2», Erlang.erlang.«is_list/1»]

local macro "options" : tactic => `(tactic|
  simp [TermsLawsTest.«depth/1», Elixir.Keyword.«get/3», Elixir.Keyword.«validate!/2», Elixir.Keyword.«validate/2»,
    Elixir.Keyword.«validate/5», Elixir.Keyword.«move_pairs!/2», Elixir.Keyword.«find_key!/3»,
    Elixir.Keyword.«fetch!/2», Erlang.lists.«keyfind/3», Erlang.erlang.«=:=/2»])

/-- The options select one number of levels, and `shape/2` calls `shape/3` with that number. -/
theorem selected {depth : Nat} {options : Term}
    (valid : TermsLawsTest.«options?/1» (D depth) options = .ok (.atom "true")) :
    ∃ levels : Nat, TermsLawsTest.«depth/1» options = .ok (.integer levels) ∧
      ∃ fields, ∀ t, Terms.«shape/2» (D depth) t options = Terms.«shape/3» (D depth) t fields (.integer levels) := by
  have start := fields_valid (default_fields depth)
  have four : Terms.«depth!/1» (.integer 4) = .ok (.integer 4) := rfl
  suffices ∃ (levels : Nat) (fields : Term), TermsLawsTest.«depth/1» options = .ok (.integer levels) ∧
      Terms.«fields!/1» (D depth) fields = .ok fields ∧
      Terms.«depth!/1» (.integer levels) = .ok (.integer levels) ∧
      Erlang.erlang.«is_list/1» options = .ok (.atom "true") ∧
      ∃ all, Elixir.Keyword.«validate!/2» (D depth) options
          (.list [.tuple #[.atom "fields", .list [.atom "reason"]], .tuple #[.atom "depth", .integer 4]]) = .ok all ∧
        Elixir.Keyword.«fetch!/2» all (.atom "fields") = .ok fields ∧
        Elixir.Keyword.«fetch!/2» all (.atom "depth") = .ok (.integer levels) by
    obtain ⟨levels, fields, read, right, deep, list, all, made, first, second⟩ := this
    exact ⟨levels, read, fields, fun t => by simp [Terms.«shape/2», list, made, first, second, right, deep]⟩
  unfold TermsLawsTest.«options?/1» at valid
  split at valid
  · refine ⟨4, _, ?_, start, four, rfl, ?_⟩ <;> options
  · refine ⟨4, _, ?_, fields_valid valid, four, rfl, ?_⟩ <;> options
  · obtain ⟨levels, rfl, right⟩ := levels_valid valid
    refine ⟨levels, _, ?_, start, right, rfl, ?_⟩ <;> options
  · simp only [Lynx.Except.andAlso_eq_true] at valid
    obtain ⟨levels, rfl, right⟩ := levels_valid valid.2
    refine ⟨levels, _, ?_, fields_valid valid.1, right, rfl, ?_⟩ <;> options
  · simp only [Lynx.Except.andAlso_eq_true] at valid
    obtain ⟨levels, rfl, right⟩ := levels_valid valid.1
    refine ⟨levels, _, ?_, fields_valid valid.2, right, rfl, ?_⟩ <;> options
  · simp at valid

theorem differ {a b : Term} (first : Term.Canonical a) (second : Term.Canonical b) (other : a ≠ b) :
    Erlang.erlang.«=:=/2» a b = .ok (.atom "false") := by
  have : Term.compareExact (Term.fuel a b) a b ≠ .eq := fun same => other (Term.eq_of_canonical first second same)
  simp [Erlang.erlang.«=:=/2», this]

/-- Two texts are equal exactly if the two forms are equal. -/
theorem same_text_same_form (a b : Form) : ∃ equal,
    Erlang.erlang.«=:=/2» (B a.text) (B b.text) = .ok equal ∧ Erlang.erlang.«=:=/2» a.term b.term = .ok equal := by
  by_cases same : a = b
  · subst same
    exact ⟨_, Erlang.erlang.«=:=/2_self» _, Erlang.erlang.«=:=/2_self» _⟩
  · refine ⟨_, differ (.bitstring _ _ _) (.bitstring _ _ _) fun texts => ?_,
      differ a.canonical b.canonical fun terms => same (Form.term_inj terms)⟩
    exact same (Form.text_inj (x := []) (y := []) (by simpa [B] using texts)).1

end Shapes
