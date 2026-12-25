module

public import Points

@[expose] public section

namespace Points

open Lynx Lynx.Term

/-- The three units of the library. -/
inductive Span
  | minute | hour | day

def Span.name : Span → String
  | .minute => "minute"
  | .hour => "hour"
  | .day => "day"

/-- The count of microseconds in a unit. -/
def Span.length : Span → Int
  | .minute => 60000000
  | .hour => 3600000000
  | .day => 86400000000

/-- The bindings of a struct after the library sets the fields below a unit to zero. -/
def floored (e : List (Term × Term)) (digits : Int) (span : Span) : List (Term × Term) :=
  let minute := mapPut (.atom "microsecond") (.tuple #[.integer 0, .integer digits])
    (mapPut (.atom "second") (.integer 0) e)
  match span with
  | .minute => minute
  | .hour => mapPut (.atom "minute") (.integer 0) minute
  | .day => mapPut (.atom "hour") (.integer 0) (mapPut (.atom "minute") (.integer 0) minute)

theorem update {e name old} (value : Term) (present : field e name = some old) :
    Erlang.maps.«update/3» (.atom name) value (.map e) = .ok (.map (mapPut (.atom name) value e)) :=
  Erlang.maps.update_of_getMapKeys (found := old) (by simp [getMapKeys_map, present])

theorem floor_fields {e h i s u p} (time : TimeFields e h i s u p) (span : Span) :
    Elixir.Shoddy.DateTimes.«floor_fields/2» (.map e) (.atom span.name) = .ok (.map (floored e p span)) := by
  have minute : Elixir.Shoddy.DateTimes.«floor_fields/2» (.map e) (.atom "minute") =
      .ok (.map (floored e p .minute)) := by
    rw [Elixir.Shoddy.DateTimes.«floor_fields/2»]
    simp [getMapKeys_map, time.microsecond, update _ time.second]
    rw [update (old := .tuple #[.integer u, .integer p]) _ (by simp [mapLookup_mapPut, time.microsecond])]
    rfl
    all_goals simp
  have hour : Elixir.Shoddy.DateTimes.«floor_fields/2» (.map e) (.atom "hour") =
      .ok (.map (floored e p .hour)) := by
    rw [Elixir.Shoddy.DateTimes.«floor_fields/2»]
    simp [minute]
    rw [update (old := .integer i) _ (by simp [floored, mapLookup_mapPut, time.minute])]
    rfl
  cases span
  · exact minute
  · exact hour
  · simp only [Span.name]
    rw [Elixir.Shoddy.DateTimes.«floor_fields/2»]
    simp [hour]
    rw [update (old := .integer h) _ (by simp [floored, mapLookup_mapPut, time.hour])]
    rfl

theorem floored_time {e h i s u p} (time : TimeFields e h i s u p) (span : Span) :
    TimeFields (floored e p span) (match span with | .day => 0 | _ => h) (match span with | .minute => i | _ => 0)
      0 0 p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := time
  cases span <;> constructor <;> simp_all [floored]

theorem floored_date {e y m d} (date : DateFields e y m d) (digits : Int) (span : Span) :
    DateFields (floored e digits span) y m d := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := date
  cases span <;> constructor <;> simp_all [floored]

/-- The library accepts this struct and this unit. -/
def Accepted (e : List (Term × Term)) (span : Span) : Kind → Prop
  | .date => False
  | .time => span ≠ .day
  | .naive => True
  | .dateTime => field e "utc_offset" = some (.integer 0) ∧ field e "std_offset" = some (.integer 0) ∧
      field e "time_zone" = some (.bitstring ⟨#[69, 116, 99, 47, 85, 84, 67]⟩ 0 (Term.Bitstring.valid_aligned _))

theorem floor_returns {e h i s u p} {kind : Kind} {span : Span} (struct : field e "__struct__" = some (.atom kind.name))
    (time : TimeFields e h i s u p) (accepted : Accepted e span kind) :
    Elixir.Shoddy.DateTimes.«floor/2» (.map e) (.atom span.name) = .ok (.map (floored e p span)) := by
  have fields := floor_fields time span
  cases kind
  · cases accepted
  · cases span <;> first
      | exact absurd rfl accepted
      | (simp only [Span.name, Kind.name] at fields struct
         simp [Elixir.Shoddy.DateTimes.«floor/2», getMapKeys_map, struct, Span.name, fields,
          Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»])
  · cases span <;> simp only [Span.name, Kind.name] at fields struct <;>
      simp [Elixir.Shoddy.DateTimes.«floor/2», struct, Span.name, fields,
        Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]
  · cases span <;> simp only [Span.name, Kind.name] at fields struct <;>
      simp [Elixir.Shoddy.DateTimes.«floor/2», struct, accepted.2.2, Span.name, fields,
        Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»]

theorem floored_other {e digits span} (name : String)
    (other : name ≠ "microsecond" ∧ name ≠ "second" ∧ name ≠ "minute" ∧ name ≠ "hour") :
    field (floored e digits span) name = field e name := by
  cases span <;> simp [floored, other]

theorem floored_accepted {e digits span kind} (accepted : Accepted e span kind) :
    Accepted (floored e digits span) span kind := by
  cases kind <;> simp only [Accepted] at accepted ⊢
  · exact accepted
  · refine ⟨?_, ?_, ?_⟩ <;> rw [floored_other _ (by decide)] <;> simp only [accepted]

theorem parts_floored (h i s u : Int) (span : Span) (iLow : 0 ≤ i) (iHigh : i ≤ 59)
    (sLow : 0 ≤ s) (sHigh : s ≤ 59)
    (uLow : 0 ≤ u) (uHigh : u ≤ 999999) (hLow : 0 ≤ h) (hHigh : h ≤ 23) (days : Int) :
    days * 86400000000 + parts (match span with | .day => 0 | _ => h) (match span with | .minute => i | _ => 0) 0 0 =
      (days * 86400000000 + parts h i s u) - (days * 86400000000 + parts h i s u) % span.length := by
  cases span <;> simp only [parts, Span.length] <;> omega

theorem floor {e kind n span} (at_ : At e kind n) (accepted : Accepted e span kind) :
    ∃ h i s u p, TimeFields e h i s u p ∧ At (floored e p span) kind (n - n % span.length) := by
  have struct := at_.struct
  cases at_ with
  | date => cases accepted
  | @time h i s u p _ time =>
    have ⟨_, _, _, _, _, a, b, c, d, f, g, j, k, _, _⟩ := time
    refine ⟨h, i, s, u, p, time, ?_⟩
    have same := parts_floored h i s u span c d f g j k a b 0
    simp only [Int.zero_mul, Int.zero_add] at same
    rw [← same]
    exact .time (by rwa [floored_other _ (by decide)]) (floored_time time span)
  | @naive y m d h i s u p _ date time =>
    have ⟨_, _, _, _, _, a, b, c, d, f, g, j, k, _, _⟩ := time
    refine ⟨h, i, s, u, p, time, ?_⟩
    rw [← parts_floored h i s u span c d f g j k a b]
    exact .naive (by rwa [floored_other _ (by decide)]) (floored_date date p span) (floored_time time span)
  | @dateTime y m d h i s u p utc std _ date time isUtc isStd =>
    have ⟨_, _, _, _, _, a, b, c, d, f, g, j, k, _, _⟩ := time
    refine ⟨h, i, s, u, p, time, ?_⟩
    have := accepted.1
    rw [isUtc] at this
    cases this
    have := accepted.2.1
    rw [isStd] at this
    cases this
    simp only [Int.add_zero, Int.zero_mul, Int.sub_zero]
    rw [← parts_floored h i s u span c d f g j k a b]
    have result := At.dateTime (by rwa [floored_other _ (by decide)]) (floored_date date p span)
      (floored_time time span)
      (by rwa [floored_other _ (by decide)]) (by rwa [floored_other _ (by decide)])
    simpa using result

theorem same_map {a b : List (Term × Term)} (same : ∀ query, mapLookup a query = mapLookup b query) :
    Erlang.erlang.«=:=/2» (.map a) (.map b) = .ok (.atom "true") := by
  have : compareExact (fuel (.map a) (.map b)) (.map a) (.map b) = .eq := by
    apply map_compareExact_eq_of_lookup
    intro query
    rw [same]
    cases mapLookup b query <;> simp
  simp [Erlang.erlang.«=:=/2», this]

theorem floored_twice (e : List (Term × Term)) (digits : Int) (span : Span) :
    Erlang.erlang.«=:=/2» (.map (floored (floored e digits span) digits span)) (.map (floored e digits span)) =
      .ok (.atom "true") := by
  refine same_map fun query => ?_
  by_cases hour : query = .atom "hour" <;> by_cases minute : query = .atom "minute" <;>
    by_cases second : query = .atom "second" <;> by_cases microsecond : query = .atom "microsecond" <;>
    cases span <;> simp [floored, mapLookup_mapPut, hour, minute, second, microsecond]

theorem unit_name {unit : Term} (known : isMember unit [.atom "minute", .atom "hour", .atom "day"] = .atom "true") :
    ∃ span : Span, unit = .atom span.name := by
  simp only [isMember_cons, isMember_nil, compareExact_eq_atom] at known
  repeat' split at known
  · exact ⟨.minute, (compareExact_eq_atom ..).mp ‹_›⟩
  · exact ⟨.hour, (compareExact_eq_atom ..).mp ‹_›⟩
  · exact ⟨.day, (compareExact_eq_atom ..).mp ‹_›⟩
  · simp at known

theorem time_unit_name {unit : Term} (known : isMember unit [.atom "minute", .atom "hour"] = .atom "true") :
    ∃ span : Span, unit = .atom span.name ∧ span ≠ .day := by
  simp only [isMember_cons, isMember_nil, compareExact_eq_atom] at known
  repeat' split at known
  · exact ⟨.minute, (compareExact_eq_atom ..).mp ‹_›, nofun⟩
  · exact ⟨.hour, (compareExact_eq_atom ..).mp ‹_›, nofun⟩
  · simp at known

theorem valid_kind {e} (kind : Kind) (struct : field e "__struct__" = some (.atom kind.name))
    (validated : Elixir.Shoddy.DateTimesLawsTest.«valid?/1» (.map e) = .ok (.atom "true")) : ∃ n, At e kind n := by
  obtain ⟨_, kind', n, same, at_⟩ := valid validated
  cases same
  have : kind = kind' := by
    rw [at_.struct] at struct
    cases kind <;> cases kind' <;> simp [Kind.name] at struct ⊢
  subst this
  exact ⟨n, at_⟩

theorem floorable {value unit : Term}
    (floorable : Elixir.Shoddy.DateTimesLawsTest.«floorable?/2» value unit = .ok (.atom "true")) :
    ∃ e kind n span, value = .map e ∧ unit = .atom (Span.name span) ∧ At e kind n ∧ Accepted e span kind := by
  unfold Elixir.Shoddy.DateTimesLawsTest.«floorable?/2» at floorable
  cases value
  case map e =>
    simp only [getMapKeys_map, List.mapM_cons, List.mapM_nil] at floorable
    cases struct : field e "__struct__" <;> simp [struct, -isMember_cons, -isMember_nil] at floorable
    split at floorable
    · rename_i same
      cases same
      simp only [Except.andAlso_eq_true, Except.ok.injEq] at floorable
      obtain ⟨span, rfl, short⟩ := time_unit_name floorable.1
      obtain ⟨n, at_⟩ := valid_kind .time struct floorable.2
      exact ⟨e, .time, n, span, rfl, rfl, at_, short⟩
    split at floorable
    · rename_i same
      cases same
      simp only [Except.andAlso_eq_true, Except.ok.injEq] at floorable
      obtain ⟨span, rfl⟩ := unit_name floorable.1
      obtain ⟨n, at_⟩ := valid_kind .naive struct floorable.2
      exact ⟨e, .naive, n, span, rfl, rfl, at_, trivial⟩
    cases std : field e "std_offset" <;> cases zone : field e "time_zone" <;> cases utc : field e "utc_offset" <;>
      simp [std, zone, utc, -isMember_cons, -isMember_nil] at floorable
    split at floorable
    · rename_i same
      cases same
      simp only [Except.andAlso_eq_true, Except.ok.injEq] at floorable
      obtain ⟨span, rfl⟩ := unit_name floorable.1
      obtain ⟨n, at_⟩ := valid_kind .dateTime struct floorable.2
      exact ⟨e, .dateTime, n, span, rfl, rfl, at_, utc, std, zone⟩
    · simp at floorable
  all_goals simp [getMapKeys] at floorable

theorem timed {value : Term} (timed : Elixir.Shoddy.DateTimesLawsTest.«timed?/1» value = .ok (.atom "true")) :
    ∃ e kind n h i s u p, value = .map e ∧ At e kind n ∧ kind ≠ .date ∧ TimeFields e h i s u p := by
  unfold Elixir.Shoddy.DateTimesLawsTest.«timed?/1» at timed
  dsimp only at timed
  split at timed
  · simp at timed
  · rename_i other
    obtain ⟨e, kind, n, rfl, at_⟩ := valid timed
    cases at_ with
    | date struct => exact absurd (by simp [getMapKeys_map, struct]) other
    | time struct time => exact ⟨e, _, _, _, _, _, _, _, rfl, .time struct time, nofun, time⟩
    | naive struct date time => exact ⟨e, _, _, _, _, _, _, _, rfl, .naive struct date time, nofun, time⟩
    | dateTime struct date time utc std =>
      exact ⟨e, _, _, _, _, _, _, _, rfl, .dateTime struct date time utc std, nofun, time⟩

/-- The name of a precision in the library. -/
def precisionName (digits : Int) : String := if digits = 3 then "millisecond" else "microsecond"

theorem precision_name {precision : Term}
    (known : isMember precision [.atom "millisecond", .atom "microsecond"] = .atom "true") :
    ∃ digits, precision = .atom (precisionName digits) ∧ (digits = 3 ∨ digits = 6) := by
  simp only [isMember_cons, isMember_nil, compareExact_eq_atom] at known
  repeat' split at known
  · exact ⟨3, (compareExact_eq_atom ..).mp ‹_›, .inl rfl⟩
  · exact ⟨6, (compareExact_eq_atom ..).mp ‹_›, .inr rfl⟩
  · simp at known

/-- The bindings of a struct with another precision. -/
abbrev withDigits (e : List (Term × Term)) (u p : Int) : List (Term × Term) :=
  mapPut (.atom "microsecond") (.tuple #[.integer u, .integer p]) e

theorem extend_returns {e kind u p digits} (struct : field e "__struct__" = some (.atom (Kind.name kind)))
    (notDate : kind ≠ .date) (time : field e "microsecond" = some (.tuple #[.integer u, .integer p]))
    (known : digits = 3 ∨ digits = 6) :
    Elixir.Shoddy.DateTimes.«extend_precision/2» (.map e) (.atom (precisionName digits)) =
      .ok (.map (withDigits e u (max p digits))) := by
  rcases known with rfl | rfl <;> cases kind <;> first
    | exact absurd rfl notDate
    | (simp only [Kind.name] at struct
       simp [Elixir.Shoddy.DateTimes.«extend_precision/2», Elixir.Shoddy.DateTimes.«digits/1», precisionName,
        struct, getMapKeys_map, time, update _ time, Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2»,
        Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»])

theorem at_with_digits {e kind n h i s u p digits} (at_ : At e kind n) (time : TimeFields e h i s u p)
    (low : 0 ≤ digits) (high : digits ≤ 6) : At (withDigits e u digits) kind n := by
  have date {y m d} (date : DateFields e y m d) : DateFields (withDigits e u digits) y m d := by
    obtain ⟨_, _, _, _, _, _, _, _⟩ := date
    constructor <;> simp_all [mapLookup_mapPut]
  have fields {h' i' s' u' p'} (time' : TimeFields e h' i' s' u' p') :
      TimeFields (withDigits e u digits) h' i' s' u' digits := by
    have same := time'.microsecond.symm.trans time.microsecond
    simp only [Option.some.injEq, tuple.injEq, Array.mk.injEq, List.cons.injEq, integer.injEq] at same
    obtain ⟨rfl, -⟩ := same
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := time'
    constructor <;> simp_all [mapLookup_mapPut]
  cases at_ with
  | date struct given => exact .date (by simpa [mapLookup_mapPut] using struct) (date given)
  | time struct given => exact .time (by simpa [mapLookup_mapPut] using struct) (fields given)
  | naive struct given given' =>
    exact .naive (by simpa [mapLookup_mapPut] using struct) (date given) (fields given')
  | dateTime struct given given' utc std =>
    exact .dateTime (by simpa [mapLookup_mapPut] using struct) (date given) (fields given')
      (by simpa [mapLookup_mapPut] using utc) (by simpa [mapLookup_mapPut] using std)

theorem with_digits_twice (e : List (Term × Term)) (u p q : Int) :
    Erlang.erlang.«=:=/2» (.map (withDigits (withDigits e u q) u p)) (.map (withDigits e u p)) =
      .ok (.atom "true") := by
  refine same_map fun query => ?_
  simp only [mapLookup_mapPut]
  split <;> rfl

theorem name_injective {a b : Span} (same : Term.atom a.name = .atom b.name) : a = b := by
  cases a <;> cases b <;> simp [Span.name] at same ⊢

theorem At.kind_unique {e kind kind' n k} (left : At e kind n) (right : At e kind' k) : kind = kind' := by
  have struct := left.struct
  rw [right.struct] at struct
  cases kind <;> cases kind' <;> simp [Kind.name] at struct ⊢

theorem lookup_digits (e : List (Term × Term)) (u p : Int) :
    field (withDigits e u p) "microsecond" = some (.tuple #[.integer u, .integer p]) := by
  simp [mapLookup_mapPut]

theorem with_digits_returns {e u p digits} (time : field e "microsecond" = some (.tuple #[.integer u, .integer p])) :
    Elixir.Shoddy.DateTimesLawsTest.«with_digits/2» (.map e) (.integer digits) =
      .ok (.map (withDigits e u digits)) := by
  simp [Elixir.Shoddy.DateTimesLawsTest.«with_digits/2», getMapKeys_map, time, update _ time]

theorem ceil_returns_start {dispatch e kind h i s u p span} (struct : field e "__struct__" = some (.atom kind.name))
    (time : TimeFields e h i s u p) (accepted : Accepted e span kind) (notTime : kind ≠ .time) :
    Elixir.Shoddy.DateTimes.«ceil/2» dispatch (.map (floored e p span)) (.atom span.name) =
      .ok (.map (floored e p span)) := by
  have struct' : field (floored e p span) "__struct__" = some (.atom kind.name) := by
    rwa [floored_other _ (by decide)]
  have accepted' := floored_accepted (digits := p) accepted
  have returned := floor_returns struct' (floored_time time span) accepted'
  have same := floored_twice e p span
  simp [Erlang.erlang.«=:=/2»] at same
  replace same := compare_eq_of_compareExact_eq _ _ same
  generalize floored e p span = start at *
  cases kind
  · cases accepted
  · exact absurd rfl notTime
  · simp only [Kind.name] at struct'
    cases span <;> simp only [Span.name] at returned ⊢ <;>
      simp [Elixir.Shoddy.DateTimes.«ceil/2», getMapKeys_map, struct', returned, same,
        Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»,
        Erlang.erlang.«and/2», Erlang.erlang.«is_atom/1»]
  · simp only [Kind.name] at struct'
    cases span <;> simp only [Span.name] at returned ⊢ <;>
      simp [Elixir.Shoddy.DateTimes.«ceil/2», getMapKeys_map, struct', accepted'.2.2, returned, same,
        Erlang.erlang.«is_map_key/2», Erlang.erlang.«map_get/2», Erlang.erlang.«==/2», Erlang.erlang.«=:=/2»,
        Erlang.erlang.«and/2», Erlang.erlang.«is_atom/1»]

end Points
