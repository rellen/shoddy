# The conventions of the functions

This page gives the rules that apply to all the functions of Shoddy. The page
of each module gives the full description of each function.

## The modules

| Module | Functions |
| --- | --- |
| `Shoddy` | `Shoddy.then_if/2`, `Shoddy.then_if/3`, `Shoddy.then_when/3`, `Shoddy.then_present/3`, `Shoddy.id/1`, `Shoddy.coalesce/2` |
| `Shoddy.Maps` | `Shoddy.Maps.put_if/3`, `Shoddy.Maps.put_present/3`, `Shoddy.Maps.get_present/3`, `Shoddy.Maps.get_path_present/3`, `Shoddy.Maps.present_keys/2`, `Shoddy.Maps.take_as/2`, `Shoddy.Maps.deep_merge/2`, `Shoddy.Maps.map_values/2`, `Shoddy.Maps.map_keys/2`, `Shoddy.Maps.put_path/3`, `Shoddy.Maps.fetch_keys/2`, `Shoddy.Maps.compact/1`, `Shoddy.Maps.increment/3`, `Shoddy.Maps.get_and_increment/3`, `Shoddy.Maps.get_or_put_lazy/3`, `Shoddy.Maps.rename_key/3`, `Shoddy.Maps.stringify_keys/1`, `Shoddy.Maps.diff/2`, `Shoddy.Maps.invert/1`, `Shoddy.Maps.text_fields/1` |
| `Shoddy.Keywords` | `Shoddy.Keywords.put_if/3`, `Shoddy.Keywords.put_present/3`, `Shoddy.Keywords.get_present/3`, `Shoddy.Keywords.compact/1` |
| `Shoddy.MapSets` | `Shoddy.MapSets.toggle/2`, `Shoddy.MapSets.toggle_all/2`, `Shoddy.MapSets.put_or_delete/3` |
| `Shoddy.Lists` | `Shoddy.Lists.duplicates/1`, `Shoddy.Lists.duplicates_by/2`, `Shoddy.Lists.has_duplicates?/1`, `Shoddy.Lists.index_by/3`, `Shoddy.Lists.single/1`, `Shoddy.Lists.group_by_in_order/2`, `Shoddy.Lists.upsert_by/4`, `Shoddy.Lists.sort_by_keys/2`, `Shoddy.Lists.compare_by_keys/3`, `Shoddy.Lists.toggle/2`, `Shoddy.Lists.move/3`, `Shoddy.Lists.sorted?/2`, `Shoddy.Lists.cycle_next/2`, `Shoddy.Lists.all_same_by?/2`, `Shoddy.Lists.join_by/4`, `Shoddy.Lists.group_join_by/4`, `Shoddy.Lists.map_with_acc/3`, `Shoddy.Lists.key_get/3`, `Shoddy.Lists.wrap_when/2`, `Shoddy.Lists.compact/1`, `Shoddy.Lists.map_present/2` |
| `Shoddy.Strings` | The guard `Shoddy.Strings.is_non_empty_string/1`, `Shoddy.Strings.presence/1`, `Shoddy.Strings.join_present/3`, `Shoddy.Strings.blank?/1`, `Shoddy.Strings.non_blank/1`, `Shoddy.Strings.truncate/3`, `Shoddy.Strings.truncate_bytes/2`, `Shoddy.Strings.split_trim/2`, `Shoddy.Strings.mask/2`, `Shoddy.Strings.ensure_prefix/2`, `Shoddy.Strings.ensure_suffix/2`, `Shoddy.Strings.upcase_first/1` |
| `Shoddy.Parse` | `Shoddy.Parse.integer/2`, `Shoddy.Parse.float/2`, `Shoddy.Parse.integer!/2`, `Shoddy.Parse.float!/2`, `Shoddy.Parse.boolean/2`, `Shoddy.Parse.one_of/2`, `Shoddy.Parse.uri/2` |
| `Shoddy.Env` | `Shoddy.Env.integer/2`, `Shoddy.Env.boolean/2`, `Shoddy.Env.list/2`, `Shoddy.Env.string/2`, `Shoddy.Env.one_of/3`, `Shoddy.Env.uri/2` |
| `Shoddy.Numbers` | `Shoddy.Numbers.ceil_div/2`, `Shoddy.Numbers.clamp/3`, `Shoddy.Numbers.mean/1` |
| `Shoddy.Terms` | `Shoddy.Terms.shape/2` |
| `Shoddy.Result` | Guards, predicates and transformations for an ok tuple and an error tuple |
| `Shoddy.Tagging` | A function for each usual tag, and `Shoddy.Tagging.tag/2` and `Shoddy.Tagging.tag/3` for the other tags |
| `Shoddy.DateTimes` | `Shoddy.DateTimes.extend_precision/2`, `Shoddy.DateTimes.floor/2`, `Shoddy.DateTimes.ceil/2`, `Shoddy.DateTimes.next_start/2`, `Shoddy.DateTimes.between?/3`, `Shoddy.DateTimes.within?/3`, `Shoddy.DateTimes.overlap?/2`, `Shoddy.DateTimes.stream/3`, `Shoddy.DateTimes.round/2` |
| `Shoddy.Tests` | `Shoddy.Tests.eventually/2`, `Shoddy.Tests.await_down/2`, `Shoddy.Tests.kill_and_wait/2`, `Shoddy.Tests.suspend/1`, `Shoddy.Tests.put_app_env/3`, `Shoddy.Tests.put_system_env/2` |

The names `Maps`, `Keywords`, `MapSets`, `Lists`, `Strings` and `DateTimes`
are in the plural. Thus an alias of one of these modules does not hide the
standard module `Map`, `Keyword`, `MapSet`, `List`, `String` or `DateTime`.

## The order of the arguments

The first argument is the value that the function operates on. Thus each
function can be a step of a pipeline.

| Module | The first argument |
| --- | --- |
| `Shoddy` | The value. For `Shoddy.coalesce/2`, the list of values. |
| `Shoddy.Maps` | The map. For `Shoddy.Maps.deep_merge/2`, the map with the lower priority. For `Shoddy.Maps.diff/2`, the old map. |
| `Shoddy.Keywords` | The keyword list. |
| `Shoddy.MapSets` | The map set. |
| `Shoddy.Lists` | The list. For `Shoddy.Lists.compare_by_keys/3`, the first of the two elements. For `Shoddy.Lists.join_by/4` and `Shoddy.Lists.group_join_by/4`, the list whose elements the result keeps. For `Shoddy.Lists.wrap_when/2`, the element. |
| `Shoddy.Strings` | The value. For `Shoddy.Strings.join_present/3`, the list of parts. |
| `Shoddy.Parse` | The text. |
| `Shoddy.Env` | The name of the environment variable. |
| `Shoddy.Numbers` | The number. For `Shoddy.Numbers.ceil_div/2`, the dividend. |
| `Shoddy.Terms` | The term. |
| `Shoddy.Result` | The result. For `Shoddy.Result.normalize/1`, the result or the tuple of three elements. For `Shoddy.Result.from_nil/2` and `Shoddy.Result.ensure/3`, the value. For `Shoddy.Result.ok_if/2`, the condition. For `Shoddy.Result.from_errors/2`, the list of errors. For `Shoddy.Result.collect/2`, the list or stream of results. For `Shoddy.Result.reduce_ok/3`, `Shoddy.Result.find_error/3`, `Shoddy.Result.traverse/2` and `Shoddy.Result.each_ok/2`, the enumerable. For `Shoddy.Result.collect_map/1`, the map of results. For `Shoddy.Result.attempt/2`, the function to call. |
| `Shoddy.Tagging` | The value that goes into the tuple. For `Shoddy.Tagging.reply_with/2` and `Shoddy.Tagging.stop_with/2`, the state. |
| `Shoddy.DateTimes` | The time value. For `Shoddy.DateTimes.between?/3` and `Shoddy.DateTimes.within?/3`, the date or the time value to examine. For `Shoddy.DateTimes.overlap?/2`, the first period. |
| `Shoddy.Tests` | The process. For `Shoddy.Tests.eventually/2`, the function. For `Shoddy.Tests.put_app_env/3`, the application. For `Shoddy.Tests.put_system_env/2`, the name of the environment variable. |

In `Shoddy.Tagging.tag/2` and `Shoddy.Tagging.tag/3`, the tag is the last
argument.

## Truthy and falsy values

A truthy value is a value that is not `nil` and not `false`. A falsy value is
`nil` or `false`. Zero, an empty string and an empty collection are truthy.
To reject `nil` and an empty string together, use the guard
`Shoddy.Strings.is_non_empty_string/1`. To change an empty string to `nil`,
use `Shoddy.Strings.presence/1`.

| Function | The value that must be truthy |
| --- | --- |
| `Shoddy.then_if/2` | The first argument. |
| `Shoddy.then_if/3` | The return value of the predicate. |
| `Shoddy.then_when/3` | The condition, which is the second argument. |
| `Shoddy.Lists.wrap_when/2` | The condition, which is the second argument. |
| `Shoddy.Maps.put_if/3` | The value to put into the map. |
| `Shoddy.Keywords.put_if/3` | The value to put into the keyword list. |
| `Shoddy.Result.ensure/3` | The return value of the predicate. |
| `Shoddy.Result.find_error/3` | The return value of the check. |
| `Shoddy.Result.ok_if/2` | The first argument. |
| `Shoddy.Tests.eventually/2` | The return value of the function. |

These functions do not use this rule:

- `Shoddy.Maps.put_present/3` ignores only `nil`.
- `Shoddy.Keywords.put_present/3` ignores only `nil`.
- `Shoddy.Maps.get_present/3`, `Shoddy.Maps.get_path_present/3` and
  `Shoddy.Keywords.get_present/3` return the default only for an absent key
  and for `nil`. They return `false`.
- `Shoddy.Maps.present_keys/2` ignores only a key with the value `nil`.
- `Shoddy.Lists.key_get/3` returns the default only for an absent key. It
  returns the value `nil` of a pair that is present.
- `Shoddy.then_present/3` ignores only `nil`. It calls the function for
  `false`.
- `Shoddy.Lists.compact/1` removes only `nil`, and
  `Shoddy.Lists.map_present/2` removes only a result that is `nil`.
- `Shoddy.Strings.join_present/3` removes `nil` and an empty string, as
  `Shoddy.Strings.presence/1` does.
- `Shoddy.Strings.non_blank/1` returns `nil` for `nil`, for a blank string
  and for a value that is not a string.
- `Shoddy.coalesce/2` rejects the values in its option `:reject`. The
  default of that option is `[nil]`.

## The suffixes of the names

The suffix of a name tells which value the function tests. A suffix is the
last part of a name.

| Suffix | The test |
| --- | --- |
| `_if` | The function tests a value that it also uses, such as the value to put. With a predicate, it tests the return value of the predicate. The value must be truthy. |
| `_when` | The function tests a condition that is a separate argument. The function does not use the condition for another purpose. The condition must be truthy. |
| `_present` | The function tests that a value is not `nil`. Thus `false` is a present value. |

For example, `Shoddy.then_if/2` tests the value that it transforms, and
`Shoddy.then_when/3` tests a condition that the caller gives.
`Shoddy.Lists.wrap_when/2` also tests a condition, and it does not examine
its element.

## Functions as arguments

| Function | Argument | Arity |
| --- | --- | --- |
| `Shoddy.then_if/2` | The function to apply. | 1 |
| `Shoddy.then_if/3` | The predicate. | 0 or 1 |
| `Shoddy.then_if/3` | The function to apply. | 1 |
| `Shoddy.then_when/3` | The function to apply. | 1 |
| `Shoddy.then_present/3` | The function to apply. | 1 |
| `Shoddy.then_present/3` | The value of the option `:default_lazy`. `Shoddy.then_present/3` calls it only for `nil`. | 0 |
| `Shoddy.Maps.map_values/2` | The function to apply to each value. | 1 |
| `Shoddy.Maps.map_keys/2` | The function to apply to each key. | 1 |
| `Shoddy.Maps.get_or_put_lazy/3` | The function that returns the value for an absent key. | 0 |
| `Shoddy.Lists.duplicates_by/2` | The function that returns the key of an element. | 1 |
| `Shoddy.Lists.index_by/3` | The function that returns the key of an element, and the function of the option `:value`. | 1 |
| `Shoddy.Lists.group_by_in_order/2` | The function that returns the key of an element. | 1 |
| `Shoddy.Lists.upsert_by/4` | The function that returns the key of an element. | 1 |
| `Shoddy.Lists.sort_by_keys/2` and `Shoddy.Lists.compare_by_keys/3` | Each function in the list of keys. It returns the value to compare. | 1 |
| `Shoddy.Lists.sorted?/2` | A sorter function. It returns `true` if its first argument can come before its second argument. | 2 |
| `Shoddy.Lists.all_same_by?/2` | The function that returns the key of an element. | 1 |
| `Shoddy.Lists.join_by/4` and `Shoddy.Lists.group_join_by/4` | The two functions that return the key of an element of each list. | 1 |
| `Shoddy.Lists.map_with_acc/3` | The function to call with each element and the accumulator. It returns a tuple of the value and the new accumulator. | 2 |
| `Shoddy.Lists.map_present/2` | The function to apply to each element. | 1 |
| `Shoddy.coalesce/2` | A value in the list. The function calls it, and it examines the result. | 0 |
| `Shoddy.Result.collect/2` | The value of the option `:on_error`. The function calls it for each error that it examines. | 1 |
| `Shoddy.Result.recover/2` | The function to call with an error. | 1 |
| `Shoddy.Result.after_ok/2` | The function to call after an ok result. | 0 |
| `Shoddy.Result.then_keep/2` | The step to call with the value. It must return a result. | 1 |
| `Shoddy.Result.ensure/3` | The predicate. | 0 or 1 |
| `Shoddy.Result.find_error/3` | The check, and the function that returns the reason for the bad element. | 1 |
| `Shoddy.Result.ok_if/2` | The reason, if it is a function. `Shoddy.Result.ok_if/2` calls it only for a falsy condition. | 0 |
| `Shoddy.Result.from_errors/2` | The function that builds the value for an empty list of errors. | 0 |
| `Shoddy.Result.reduce_ok/3` | The function to call with each element and the accumulator. It must return a result. | 2 |
| `Shoddy.Result.traverse/2` and `Shoddy.Result.each_ok/2` | The function to call with each element. It must return a result. | 1 |
| `Shoddy.Result.attempt/2` | The function to call. | 0 |
| `Shoddy.Result.unwrap_lazy/2` | The function that returns the default for an error. | 0 |
| `Shoddy.Result.unwrap!/2` | The function that returns the message. It receives the reason. | 1 |
| `Shoddy.Tests.eventually/2` | The function to call until it returns a truthy value. | 0 |

`Shoddy.coalesce/2` does not call a function of arity 0 if the option
`call_functions?` is `false`. It never calls a function of another arity.

## Results

`Shoddy.Result` accepts four forms of a result:

| Form | Kind |
| --- | --- |
| `{:ok, value}` | An ok result with a value. |
| `:ok` | An ok result with no value. |
| `{:error, reason}` | An error result with a reason. |
| `:error` | An error result with no reason. |

A bare `:ok` has the value `nil`, and a bare `:error` has the reason `nil`:

- `Shoddy.Result.unwrap/2`, `Shoddy.Result.unwrap_lazy/2`,
  `Shoddy.Result.unwrap!/1` and `Shoddy.Result.unwrap!/2` return `nil` for a
  bare `:ok`. `Shoddy.Result.unwrap!/2` gives the reason `nil` to its
  function for a bare `:error`.
- `Shoddy.Result.collect/2` and `Shoddy.Result.traverse/2` put `nil` into
  their list for a bare `:ok`.
- `Shoddy.Result.reduce_ok/3` uses `nil` as the new accumulator for a bare
  `:ok`.
- `Shoddy.Result.collect_map/1` gives the value `nil` for a bare `:ok`, and
  the reason `nil` for a bare `:error`.

`Shoddy.Result.recover/2` and the function of the option `:on_error` of
`Shoddy.Result.collect/2` receive the error as it is: `{:error, reason}` or a
bare `:error`.

`Shoddy.Result` does not accept a tuple with three elements, such as
`{:ok, value, extra}`. Give such a tuple to `Shoddy.Result.normalize/1`
first.

`Shoddy.Lists.single/1`, `Shoddy.Maps.fetch_keys/2` and most functions of
`Shoddy.Parse` also return a result: `{:ok, value}` or `{:error, reason}`.
Thus the functions of `Shoddy.Result` accept their return values.
`Shoddy.Parse.integer!/2` and `Shoddy.Parse.float!/2` return the number, and
they raise `ArgumentError` for an error.

The functions of `Shoddy.Parse` accept a value of each type as the text.
For a value that is not a string, they return `{:error, :not_a_string}`.
`Shoddy.Parse.integer!/2` and `Shoddy.Parse.float!/2` raise `ArgumentError`
for such a value.

## Equality

These functions compare two values with the strict equality operator
`===/2`. Thus the integer `1` and the float `1.0` are two different values.

- `Shoddy.coalesce/2`, for the values in its option `:reject`.
- `Shoddy.MapSets.toggle/2`, `Shoddy.MapSets.toggle_all/2` and
  `Shoddy.MapSets.put_or_delete/3`, for the
  elements of the map set.
- `Shoddy.Lists.duplicates/1` and `Shoddy.Lists.has_duplicates?/1`, for the
  elements of the list.
- `Shoddy.Lists.duplicates_by/2`, for the keys of the elements.
- `Shoddy.Lists.index_by/3`, for the keys of the elements.
- `Shoddy.Lists.group_by_in_order/2` and `Shoddy.Lists.upsert_by/4`, for the
  keys of the elements.
- `Shoddy.Lists.toggle/2` and `Shoddy.Lists.cycle_next/2`, for the elements.
- `Shoddy.Lists.all_same_by?/2`, `Shoddy.Lists.join_by/4`,
  `Shoddy.Lists.group_join_by/4` and `Shoddy.Lists.key_get/3`, for the keys.
- `Shoddy.Maps.map_keys/2`, for the new keys.
- `Shoddy.Maps.fetch_keys/2`, for the keys to take.
- `Shoddy.Maps.diff/2`, for the values.
- `Shoddy.Maps.rename_key/3` and `Shoddy.Maps.invert/1`, for the keys.

## Errors

| Exception | Cause |
| --- | --- |
| `FunctionClauseError` | An argument of the wrong type, such as a list as the first argument of `Shoddy.Maps.put_if/3`. |
| `FunctionClauseError` | A function of the wrong arity. |
| `FunctionClauseError` | A function as the condition of `Shoddy.then_when/3`. |
| `FunctionClauseError` | A third argument of `Shoddy.MapSets.put_or_delete/3` that is not `true` or `false`. |
| `FunctionClauseError` | A struct as the argument `mapping` of `Shoddy.Maps.take_as/2`. |
| `FunctionClauseError` | A struct as an argument of `Shoddy.Maps.deep_merge/2`. |
| `FunctionClauseError` | A struct as an argument of `Shoddy.Maps.map_values/2`, `Shoddy.Maps.map_keys/2`, `Shoddy.Maps.compact/1`, `Shoddy.Maps.increment/3`, `Shoddy.Maps.get_and_increment/3`, `Shoddy.Maps.get_or_put_lazy/3`, `Shoddy.Maps.rename_key/3`, `Shoddy.Maps.stringify_keys/1`, `Shoddy.Maps.diff/2` or `Shoddy.Maps.invert/1`. `Shoddy.Maps.text_fields/1` accepts each value. |
| `FunctionClauseError` | An empty path for `Shoddy.Maps.put_path/3` and `Shoddy.Maps.get_path_present/3`. |
| `FunctionClauseError` | An empty list of keys for `Shoddy.Lists.sort_by_keys/2` and `Shoddy.Lists.compare_by_keys/3`. |
| `FunctionClauseError` | An empty list for `Shoddy.Lists.cycle_next/2`, or a negative index for `Shoddy.Lists.move/3`. |
| `FunctionClauseError` | A value that is not `nil` or a string, for `Shoddy.Strings.blank?/1`. |
| `FunctionClauseError` | A struct, or a value that is not a result, for `Shoddy.Result.collect_map/1`. |
| `FunctionClauseError` | A divisor of zero, or a value that is not an integer, for `Shoddy.Numbers.ceil_div/2`. |
| `FunctionClauseError` | A first argument of `Shoddy.Result.collect/2` that is not a list, a struct or a function of arity 2. A map is not accepted. |
| `FunctionClauseError` | An input to a function of `Shoddy.Result` that is not a result, or an element of the first argument of `Shoddy.Result.collect/2` that is not a result. `Shoddy.Result.ok?/1`, `Shoddy.Result.error?/1`, `Shoddy.Result.flatten/1`, `Shoddy.Result.from_nil/2`, `Shoddy.Result.ensure/3` and `Shoddy.Result.ok_if/2` accept each value. `Shoddy.Result.from_errors/2` accepts only a list as its first argument. |
| `FunctionClauseError` | The precision `:second` for `Shoddy.DateTimes.extend_precision/2`. |
| `FunctionClauseError` | A `DateTime` in a time zone other than UTC, or a `Time` with the unit `:day`, for `Shoddy.DateTimes.floor/2`. |
| `FunctionClauseError` | A `DateTime` in a time zone other than UTC, or a `Time`, for `Shoddy.DateTimes.ceil/2`. |
| `FunctionClauseError` | A `DateTime` in a time zone other than UTC, a `Time` or a `Date`, for `Shoddy.DateTimes.next_start/2`. |
| `FunctionClauseError` | A period that is not a tuple of two values, or four values that do not have the same type, for `Shoddy.DateTimes.overlap?/2`. |
| `FunctionClauseError` | Two values that are not both a `NaiveDateTime` or both a `DateTime` in UTC, for `Shoddy.DateTimes.stream/3`. |
| `FunctionClauseError` | A `DateTime` in a time zone other than UTC, a `Time` or a `Date`, for `Shoddy.DateTimes.round/2`. |
| `FunctionClauseError` | Three values that do not have the same type, or a value that is not a `Date`, a `Time`, a `NaiveDateTime` or a `DateTime`, for `Shoddy.DateTimes.between?/3` and `Shoddy.DateTimes.within?/3`. The last value of `Shoddy.DateTimes.within?/3` can also be `nil`. |
| `FunctionClauseError` | A timeout that is not an integer from 0 to 4_294_967_295, for `Shoddy.Tests.await_down/2` and `Shoddy.Tests.kill_and_wait/2`. |
| `ArgumentError` | An unknown option, or an option value of the wrong type, for `Shoddy.coalesce/2`. |
| `ArgumentError` | An unknown option, the options `:default` and `:default_lazy` together, or a `:default_lazy` that is not a function of arity 0, for `Shoddy.then_present/3`. |
| `ArgumentError` | A part that is not a string or `nil`, or an unknown option, for `Shoddy.Strings.join_present/3`. |
| `ArgumentError` | An unknown option, an omission that is not a string, or an omission that is longer than the maximum, for `Shoddy.Strings.truncate/3`. The function checks the omission also for a string that it does not shorten. |
| `ArgumentError` | An unknown option, a limit that is not an integer or `nil`, or a `:min` that is higher than `:max`, for `Shoddy.Parse.integer/2`. |
| `ArgumentError` | An unknown option, a limit that is not a number or `nil`, or a `:min` that is higher than `:max`, for `Shoddy.Parse.float/2`. |
| `ArgumentError` | Incorrect text, for `Shoddy.Parse.integer!/2` and `Shoddy.Parse.float!/2`. The message gives the text and the reason. A wrong option, as for `Shoddy.Parse.integer/2` and `Shoddy.Parse.float/2`. |
| `ArgumentError` | An unknown option, a value that is not a list of strings, or a text in the two lists, for `Shoddy.Parse.boolean/2`. |
| `ArgumentError` | An allowed list that is not a list of atoms and not a keyword list, for `Shoddy.Parse.one_of/2`. |
| `ArgumentError` | An unknown option, or a `:schemes` that is not a list of strings or `nil`, for `Shoddy.Parse.uri/2`. |
| `ArgumentError` | An unknown option or an unknown option value for `Shoddy.Result.collect/2`, or a return value of the function of `:on_error` that is not in its list. |
| `ArgumentError` | A value that is not a result and not a tuple of three elements with `:ok` or `:error` first, for `Shoddy.Result.normalize/1`. |
| `ArgumentError` | An error result for `Shoddy.Result.unwrap!/1` and `Shoddy.Result.unwrap!/2`. A function of `Shoddy.Result.unwrap!/2` that returns a value that is not a string. |
| `ArgumentError` | A return value of the function that is not a result, for `Shoddy.Result.reduce_ok/3`, `Shoddy.Result.traverse/2`, `Shoddy.Result.each_ok/2` and `Shoddy.Result.then_keep/2`. |
| `ArgumentError` | An unknown option, no exception module in `:rescue` and no class in `:catch`, a module in `:rescue` that is not an exception, or a class in `:catch` other than `:exit`, for `Shoddy.Result.attempt/2`. |
| `ArgumentError` | More than one key of the argument `mapping` with the same new name, or the new name `:__struct__`, for `Shoddy.Maps.take_as/2`. |
| `ArgumentError` | More than one key with the same new key, for `Shoddy.Maps.map_keys/2` and `Shoddy.Maps.stringify_keys/1`. A list key that `to_string/1` cannot convert, such as `[:a]`, for `Shoddy.Maps.stringify_keys/1`. |
| `ArgumentError` | A new key that is already in the map, for `Shoddy.Maps.rename_key/3`. |
| `ArgumentError` | More than one key with the same value, for `Shoddy.Maps.invert/1`. |
| `ArithmeticError` | A value that is not a number, for `Shoddy.Maps.increment/3`, `Shoddy.Maps.get_and_increment/3` and `Shoddy.Numbers.mean/1`. A mean that is too large for a float, for `Shoddy.Numbers.mean/1`. |
| `ArgumentError` | A value on the path that is not a map and not `nil`, for `Shoddy.Maps.put_path/3`. |
| `ArgumentError` | More than one element with the same key, for `Shoddy.Lists.index_by/3` with the default `on_duplicate: :raise`. An unknown option, a `:value` that is not a function of arity 1, or an `:on_duplicate` other than `:raise`, `:first` and `:last`. |
| `ArgumentError` | An unknown option or a value of `:at` other than `:end` and `:start`, for `Shoddy.Lists.upsert_by/4`. |
| `ArgumentError` | A key in a wrong form, or a module that does not export `compare/2`, for `Shoddy.Lists.sort_by_keys/2` and `Shoddy.Lists.compare_by_keys/3`. |
| `ArgumentError` | A sorter in a wrong form, or a module that does not export `compare/2`, for `Shoddy.Lists.sorted?/2`. An atom other than `:asc` and `:desc` counts as a module. |
| `ArgumentError` | An index that is not in the list, for `Shoddy.Lists.move/3`. |
| `ArgumentError` | An element that is not in the list, for `Shoddy.Lists.cycle_next/2`. |
| `ArgumentError` | More than one element of the second list with the same key, for `Shoddy.Lists.join_by/4`. This rule does not apply to the key `nil`. |
| `ArgumentError` | The key `:__struct__` for a plain map, for `Shoddy.Maps.put_if/3`, `Shoddy.Maps.put_present/3`, `Shoddy.Maps.put_path/3`, `Shoddy.Maps.increment/3`, `Shoddy.Maps.get_and_increment/3`, `Shoddy.Maps.get_or_put_lazy/3`, `Shoddy.Maps.rename_key/3`, `Shoddy.Maps.map_keys/2`, `Shoddy.Maps.invert/1` and `Shoddy.Maps.take_as/2`. The map would then be a struct. |
| `ArgumentError` | A minimum that is higher than the maximum, for `Shoddy.Numbers.clamp/3`. |
| `ArgumentError` | An unknown option, a `:fields` that is not a list of atoms, or a `:depth` that is not a non-negative integer, for `Shoddy.Terms.shape/2`. |
| `ArgumentError` | An unknown option, a count that is not a non-negative integer, or a `:char` that is not a string of exactly one grapheme, for `Shoddy.Strings.mask/2`. |
| `ArgumentError` | An empty separator, an empty list, or a list with a value that is not a non-empty string, for `Shoddy.Strings.split_trim/2`. |
| `ArgumentError` | A value of the variable that is not correct, or an unknown or wrong option, for `Shoddy.Env.integer/2`, `Shoddy.Env.boolean/2`, `Shoddy.Env.list/2`, `Shoddy.Env.string/2`, `Shoddy.Env.one_of/3` and `Shoddy.Env.uri/2`. An allowed list that is not a list of atoms and not a keyword list, for `Shoddy.Env.one_of/3`. A value that is shorter than the option `:min_bytes`, for `Shoddy.Env.string/2`. A URL without a scheme or a host, or with a scheme that is not permitted, for `Shoddy.Env.uri/2`. The function checks the options also if the variable is absent. An absent variable or a blank value without the option `:default`. A blank value is empty or contains only whitespace. For `Shoddy.Env.list/2`, a value without a list element is also blank. |
| `ArgumentError` | An unknown option, a `:timeout` that is not a non-negative integer, or an `:interval` that is not a positive integer, for `Shoddy.Tests.eventually/2`. |
| `ArgumentError` | A caller that is not the test process, for `Shoddy.Tests.suspend/1`, `Shoddy.Tests.put_app_env/3` and `Shoddy.Tests.put_system_env/2`. ExUnit raises this error. |
| `KeyError` | A key that is not a field of the struct, for `Shoddy.Maps.put_if/3`, `Shoddy.Maps.put_present/3` and `Shoddy.Maps.put_path/3` with a struct. The key `:__struct__` is not a field. `Shoddy.Maps.put_if/3` and `Shoddy.Maps.put_present/3` raise this error also if they do not put the value. |
| `KeyError` | A key of the list that is not in the map, for `Shoddy.Maps.present_keys/2`. |
| `Protocol.UndefinedError` | A struct that does not implement `Enumerable`, as the first argument of `Shoddy.Result.collect/2`, or a first argument of `Shoddy.Result.reduce_ok/3`, `Shoddy.Result.find_error/3`, `Shoddy.Result.traverse/2` or `Shoddy.Result.each_ok/2` that is not enumerable. A key that does not implement `String.Chars`, such as a tuple, for `Shoddy.Maps.stringify_keys/1`. |
| `ExUnit.AssertionError` | A process that does not stop before the timeout, for `Shoddy.Tests.await_down/2` and `Shoddy.Tests.kill_and_wait/2`. |

## Names

| Name | Rule |
| --- | --- |
| Ends in `?` | The function returns a boolean. It raises an exception only for an argument of the wrong type. |
| Ends in `!` | The function raises an exception for an error result. |
| Starts with `is_` | The name is a guard. Require or import the module before you use it. |
| Ends in `_if` | The function acts only if a condition is truthy. The condition is the value, or the return value of a predicate. See [Truthy and falsy values](#truthy-and-falsy-values). |
| Ends in `_present` | The function acts for each value that is not `nil`. It acts also for `false`. |
| Ends in `_by` | The function takes a function of arity 1 that returns the key of an element, as `Enum.uniq_by/2` does. |
