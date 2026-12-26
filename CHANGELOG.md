# Changelog

This file lists the changes to Shoddy in each release. `CLAUDE.md` gives the
rules for versions and releases.

## Unreleased

Shoddy has no release yet. The first release contains these modules:

- `Shoddy`
- `Shoddy.Maps`
- `Shoddy.Keywords`
- `Shoddy.MapSets`
- `Shoddy.Lists`
- `Shoddy.Strings`
- `Shoddy.Parse`
- `Shoddy.Env`
- `Shoddy.Numbers`
- `Shoddy.Result`
- `Shoddy.Tagging`
- `Shoddy.DateTimes`
- `Shoddy.Tests`
- `Shoddy.Terms`

The first release also contains these changes:

- Add `Shoddy.Result.collect/2`. It converts a list of results into one
  result. The option `:on_error` stops at the first error, skips each error,
  returns the reason of each error, or calls a function for each error.
- Add `Shoddy.Maps.put_present/3`. It puts a value into a map if the value
  is not `nil`, so it keeps `false`.
- Add `Shoddy.DateTimes.floor/2`. It rounds a time value down to the start
  of a minute, an hour or a day.
- Breaking: `Shoddy.Maps.put_if/3` and `Shoddy.Maps.put_present/3` raise
  `KeyError` for a struct and a key that is not a field of the struct. They
  raise this error also if they do not put the value. The key `:__struct__`
  is not a field. For a plain map, each function of `Shoddy.Maps` that puts
  a key raises `ArgumentError` for the key `:__struct__`.
- Add `Shoddy.Keywords` with `put_if/3` and `put_present/3`. They put a
  value into a keyword list with `Keyword.put/3`, which deletes each entry
  for the key.
- Add `Shoddy.Result.recover/2`. It calls a function with an error as it is,
  and the function returns a new result.
- Add `Shoddy.Result.ensure/3`. It returns an ok tuple if a predicate
  returns a truthy value, and an error tuple with a given reason otherwise.
- Add `Shoddy.Lists` with `duplicates/1` and `has_duplicates?/1`.
  `duplicates/1` returns each element that occurs more than one time in a
  list. `has_duplicates?/1` returns `true` if such an element exists.
- Add `Shoddy.Maps.take_as/2`. It takes keys from a map, and gives each key
  a new name from its argument `mapping`.
- `Shoddy.Result.collect/2` accepts a stream or another struct that implements
  `Enumerable`. With `on_error: :halt`, it reads no element after the first
  error, so a stream from `Stream.map/2` stops the operation at that error.
- Breaking: `Shoddy.MapSets.toggle_all/2` toggles each element of the list
  one time, also if the list contains the element more than one time. The
  result is equal to the result of `MapSet.symmetric_difference/2` with a map
  set of the list.
- Add `Shoddy.then_present/3`. It applies a function to a value that is not
  `nil`, and it returns the option `:default` for `nil`.
- Add `Shoddy.Lists.duplicates_by/2`. It returns a map from each key that
  more than one element has to the elements that have that key.
- Add `Shoddy.Lists.single/1`. It returns the only element of a list in an
  ok tuple. It returns `{:error, :empty}` for an empty list and
  `{:error, {:many, count}}` for more than one element.
- Add `Shoddy.Maps.deep_merge/2`. It merges two maps, and it merges each
  nested plain map of the same key. The right side replaces each other
  value, also a struct, a list and a keyword list.
- Add `Shoddy.DateTimes.ceil/2`. It rounds a time value up to the start of
  a minute, an hour or a day. A value at the start of a unit stays the same.
  It accepts a `NaiveDateTime` and a `DateTime` in UTC, but not a `Time`.
- Add `Shoddy.Strings` with the guard `is_non_empty_string/1` and the
  function `presence/1`. The guard accepts a binary that contains at least
  one byte. It rejects `nil`, `""` and each value that is not a binary.
  `presence/1` changes `""` to `nil`, and it returns each other value with
  no change.
- Add `Shoddy.Parse` with `integer/2` and `one_of/2`. `integer/2` converts
  text into an integer only if the text contains only the integer. The
  options `:min` and `:max` set a range. `one_of/2` converts text into an
  atom from a list, and it never makes a new atom.
- Add `Shoddy.Lists.index_by/2`. It returns a map from the key of each
  element to the element. It raises `ArgumentError` if more than one
  element has the same key.
- Add `Shoddy.Maps.get_present/3` and `Shoddy.Keywords.get_present/3`. They
  return the value of a key, or a default for an absent key and for `nil`.
  They return `false` with no change.
- Add `Shoddy.Result.reduce_ok/3`. It reduces an enumerable with a function
  that returns a result. It stops at the first error, also for a stream.
- Add `Shoddy.Strings.truncate/3`. It shortens a string to a maximum number
  of graphemes, and it puts the option `:omission` at the end. The omission
  is part of the maximum length.
- Add `Shoddy.DateTimes.between?/3`. It returns `true` if a date or a time
  is in a period that includes its first value and excludes its last value.
  It accepts a `DateTime` in each time zone.
- Add `Shoddy.Maps.map_values/2` and `Shoddy.Maps.map_keys/2`. They apply a
  function to each value or to each key. `map_keys/2` raises
  `ArgumentError` if two keys get the same new key.
- Add `Shoddy.Maps.put_path/3`. It puts a value into a nested map, and it
  makes each map on the path that is absent or `nil`.
- Add `Shoddy.Maps.fetch_keys/2`. It returns the given keys of a map, or
  `{:error, {:missing_keys, keys}}` with the keys that are absent. For a
  struct, the key `:__struct__` is absent.
- Add `Shoddy.Lists.group_by_in_order/2`. It puts the elements into groups
  by key, and it returns a list of groups in the order of the input.
- Add `Shoddy.Lists.upsert_by/4`. It replaces the element with the same key
  at its position, or it adds the element at the end or at the start.
- Add `Shoddy.Lists.sort_by_keys/2`. It sorts by more than one key, with a
  direction for each key and an optional module for `compare/2`.
- Add `Shoddy.Strings.blank?/1`. It returns `true` for `nil`, an empty
  string and a string that contains only whitespace.
- Add `Shoddy.Strings.split_trim/2`. It splits a string, trims each value,
  and removes each empty value. It raises `ArgumentError` for an empty
  separator.
- Add `Shoddy.Strings.truncate_bytes/2`. It shortens a string to a maximum
  number of bytes, and it never cuts a grapheme.
- Add `Shoddy.Parse.float/2`. It converts text into a float only if the
  text contains only the number. It takes `:min` and `:max`, as
  `integer/2` does. A number that is too large for a float gives
  `{:error, :not_a_float}`.
- Add `Shoddy.Parse.boolean/2`. It accepts `"true"` and `"false"` by
  default. The options `:true_values` and `:false_values` change the lists.
- Add `Shoddy.Env` with `integer/2` and `boolean/2`. They read a value from
  an environment variable, for `config/runtime.exs`. They raise an
  exception for a wrong value or a wrong option, also if the variable is
  absent. They remove the whitespace at the start and at the end of the
  value. They return the default for a blank value, and they raise
  `ArgumentError` for a blank value without a default.
- Add `Shoddy.Numbers` with `ceil_div/2` and `clamp/3`. `ceil_div/2`
  divides two integers and rounds up, with no float. `clamp/3` keeps a
  number in a range.
- Add `Shoddy.DateTimes.next_start/2`. It returns the start of the next
  minute, hour or day. The result is always after the value.
- Add `Shoddy.DateTimes.overlap?/2`. It returns `true` if two periods have a
  value in common. Two periods that only touch do not overlap.
- Add `Shoddy.Result.collect_map/1`. It converts a map of results into one
  result. For errors, it returns a map of each reason, with the same keys.
- Add `Shoddy.Result.attempt/2`. It calls a function, and it converts the
  exceptions of the option `:rescue` into an error result. Each other
  error continues as the original term.
- Add `Shoddy.Maps.compact/1`, `increment/3`, `rename_key/3`,
  `stringify_keys/1`, `diff/2` and `invert/1`. The functions that change
  keys raise `ArgumentError` if an entry would go.
- Add `Shoddy.Keywords.compact/1`. It removes each entry with `nil`.
- Add `Shoddy.Lists.toggle/2`, `move/3`, `sorted?/2`, `cycle_next/2`,
  `all_same_by?/2` and `join_by/4`. `sorted?/2` accepts each sorter of
  `Enum.sort/2`. In `join_by/4`, a `nil` key never matches.
- Add `Shoddy.Strings.mask/2`, `ensure_prefix/2` and `ensure_suffix/2`.
  `mask/2` never shows more than half of the string, and its option
  `:char` must be one grapheme that stays separate from a copy of itself.
  The result always has the length of the input.
- Add `Shoddy.Env.list/2`. It reads a list of strings from an environment
  variable. A value without a list element is blank.
- Add `Shoddy.Numbers.mean/1`. It returns `{:error, :empty}` for an empty
  list. It returns the mean also if the sum is too large for a float.
- Add `Shoddy.DateTimes.stream/3`. It returns a stream of values one unit
  apart, from the first value and before the last value.
- Add `Shoddy.DateTimes.round/2`. It rounds a value to the nearest start of
  a unit, and a value at the middle rounds up.
- Add `Shoddy.Result.unwrap_lazy/2`. It calls a function for the default of
  an error, and it does not call the function for an ok result.
- Add `Shoddy.Env.string/2`. It reads a string from an environment variable
  and trims it. It treats a blank value as an absent value. The option
  `:min_bytes` rejects a short value, and its message does not contain the
  value.
- Add the option `:digits` to `Shoddy.Env.boolean/2`. With `digits: true`,
  the function also accepts `"1"` for `true` and `"0"` for `false`.
- Add `Shoddy.Env.one_of/3`. It reads one value from a list of atoms or a
  keyword list. The message for a value that is not allowed gives the
  allowed names.
- `Shoddy.Parse.one_of/2` also accepts a keyword list. It then returns the
  value of the key that has the text as its name.
- The functions of `Shoddy.Parse` return `{:error, :not_a_string}` for a
  value that is not a string. Before this change, they raised
  `FunctionClauseError`.
- Add `Shoddy.Parse.integer!/2` and `Shoddy.Parse.float!/2`. They return the
  number, and they raise `ArgumentError` with the text and the reason for
  incorrect text.
- Add `Shoddy.Result.unwrap!/2`. For an error, it raises `ArgumentError`
  with a message that you give. The message can be a string or a function
  of the reason.
- Add `Shoddy.Result.find_error/3`. It returns an error for the first
  element of an enumerable that fails a check, or `:ok`.
- Add `Shoddy.Result.traverse/2` and `Shoddy.Result.each_ok/2`. They call a
  function that can fail for each element, and they stop at the first
  error. `traverse/2` returns the values, and `each_ok/2` returns `:ok`.
- Add `Shoddy.Result.ok_if/2`. It returns `:ok` for a truthy condition, or
  an error with the reason. A reason that is a function of arity 0 runs
  only for a falsy condition.
- Add `Shoddy.Result.from_errors/2`. For an empty list of errors, it builds
  a value and returns it in an ok tuple. Otherwise, it returns the errors.
- Add `Shoddy.Result.normalize/1`. It converts `{:ok, value, extra}` into
  `{:ok, {value, extra}}` and `{:error, first, second}` into
  `{:error, {first, second}}`. It keeps each element.
- Add the option `:catch` to `Shoddy.Result.attempt/2`. With
  `catch: [:exit]`, an exit, such as the exit of `GenServer.call/3`, gives
  `{:error, {:exit, reason}}`. The option `:rescue` is now optional, but
  the function needs `:rescue`, `:catch`, or both.
- Add `Shoddy.Result.after_ok/2`. It calls a function of arity 0 after `:ok`
  or an ok tuple, so a pipeline can continue after a bare `:ok`.
- Add `Shoddy.Result.then_keep/2`. It calls a step that can fail, and it
  returns the value before the step, or the error of the step.
- Add `Shoddy.Lists.compare_by_keys/3`. It compares two elements by the
  keys of `Shoddy.Lists.sort_by_keys/2`, and it returns `:lt`, `:eq` or
  `:gt`.
- Add `Shoddy.Lists.group_join_by/4`. It puts each element of the first list
  with each element of the second list that has the same key.
- Add the options `:value` and `:on_duplicate` to `Shoddy.Lists.index_by/3`.
  `:value` is a function that returns the value for an element.
  `:on_duplicate` keeps the first or the last element of a key that is not
  unique. The default still raises `ArgumentError`.
- Add `Shoddy.Lists.map_with_acc/3`. It maps a list with a function that
  also carries an accumulator, and it returns only the list of values.
- Add `Shoddy.Lists.key_get/3`. It returns the value of a key in a list of
  pairs, or a default. The key can be a string or a value of another type.
- Add `Shoddy.then_when/3`. It applies a function to a value if a condition
  is truthy. The condition is a value, and not a predicate.
- Add the option `:default_lazy` to `Shoddy.then_present/3`. It is a
  function of arity 0 that returns the default, and the function calls it
  only for `nil`.
- Add `Shoddy.Lists.wrap_when/2`. It returns a list of one element if a
  condition is truthy, or an empty list.
- Add `Shoddy.MapSets.put_or_delete/3`. It puts an element into a map set
  for `true`, and it deletes the element for `false`.
- Add `Shoddy.Lists.compact/1`. It removes each `nil` from a list, and it
  keeps `false`.
- Add `Shoddy.Lists.map_present/2`. It maps a list, and it removes each
  result that is `nil`.
- Add `Shoddy.Strings.join_present/3`. It joins the parts of a list that are
  not `nil` and not an empty string. The option `:default` gives the result
  when no part is present.
- Add `Shoddy.Tagging.ok/2` and `Shoddy.Tagging.error/2`. They put two
  values into a tagged tuple of three elements.
- Add `Shoddy.Tagging.reply_with/2` and `Shoddy.Tagging.stop_with/2`. They
  take the state first, so a pipeline that changes the state can end with
  them.
- Add `Shoddy.Maps.present_keys/2`. It returns the keys of a list that have
  a value that is not `nil` in a map.
- Add `Shoddy.Maps.get_path_present/3`. It reads a value at a path of keys
  in maps and structs, with a default for an absent key and for `nil`.
- Add `Shoddy.Maps.get_and_increment/3`. It adds a number to the value of a
  key, and it returns the new value and the map.
- Add `Shoddy.Maps.get_or_put_lazy/3`. It returns the value of a key and the
  map. For an absent key, it puts the result of a function into the map.
- Add `Shoddy.Strings.upcase_first/1`. It changes the first grapheme of a
  string to upper case, and it keeps the rest with no change.
- Add `Shoddy.DateTimes.within?/3`. It returns `true` if a date or a time
  is in a period that includes its last value. A last value of `nil` gives
  a period with no end.
- Add `Shoddy.Tests` with `eventually/2`, `await_down/2`, `kill_and_wait/2`,
  `suspend/1`, `put_app_env/3` and `put_system_env/2`, for ExUnit tests of
  processes and of the environment. A release does not get ExUnit from
  Shoddy.
- Add `Shoddy.Strings.non_blank/1`. It returns a string that is not blank,
  or `nil` for each other value, also for a value that is not a string.
- Breaking: The functions of `Shoddy.Env` raise `ArgumentError` for an
  absent variable without the option `:default`. They do not raise
  `System.EnvError`. The message says that the variable is not set.
- Add the option `:hint` to each function of `Shoddy.Env`. The function
  adds the hint on a new line at the end of the message for an absent, a
  blank or a wrong value.
- Add `Shoddy.Parse.uri/2`. It converts text into a `URI` with a scheme and
  a host. The option `:schemes` gives the permitted schemes.
- Add `Shoddy.Env.uri/2`. It reads a URL with a scheme and a host, and it
  returns the string. The message for a wrong value does not contain the
  value, because a URL often contains a password.
- Breaking: `ErlangError` in the option `:rescue` of
  `Shoddy.Result.attempt/2` matches each Erlang error, as a `rescue` clause
  does. Thus it now rescues an error such as `:badarg`. For each Erlang
  error that it rescues, `attempt/2` returns the exception of a `rescue`
  clause, with the same message.
- Add `Shoddy.Terms.shape/2`. It describes the form of a term for a log,
  and it hides the data in the term. It shows the atoms, the kind of each
  other value, and the module of an exception.
- Add `Shoddy.Maps.text_fields/1`. It keeps the fields of a form that
  contain text or a list of text, and it removes each other field. It
  accepts a value of each type, and it returns an empty map for a value
  that is not a plain map.
- Correct `Shoddy.Terms.shape/2` for a map that has the key
  `:__exception__` and is not a struct. The function now shows the size of
  the map. Before, it raised `FunctionClauseError`.
- Correct `Shoddy.Parse.uri/2` for text that is not valid UTF-8. The function
  now returns `{:error, :not_a_uri}`. Before, it raised
  `FunctionClauseError`.
- Correct `Shoddy.Tests.kill_and_wait/2` and `Shoddy.Tests.await_down/2` for
  a timeout that is higher than 4_294_967_295 milliseconds. The functions
  now raise `FunctionClauseError` first. Before, `kill_and_wait/2` killed the
  process and then raised `ErlangError`.
