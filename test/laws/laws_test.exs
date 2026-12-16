defmodule Shoddy.LawsTest do
  # Lynx translates the code of each law to Lean, and Lean examines each proof.
  # Each laws group is one test with the tag :laws. `mix test` excludes this
  # tag, and `mix test --only laws` runs these groups. Lynx advises one group at
  # a time, so this module is not async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Numbers
  alias Shoddy.Strings
  alias Shoddy.Tagging

  # ceil_div/2 returns the lowest quotient whose product with the divisor is
  # not lower than the dividend.
  def ceil_div_bounds(dividend, divisor) do
    quotient = Numbers.ceil_div(dividend, divisor)
    quotient * divisor >= dividend and (quotient - 1) * divisor < dividend
  end

  # The result of clamp/3 is in the range, and a value in the range does not
  # change.
  def clamp_in_range(value, min, max) do
    result = Numbers.clamp(value, min, max)
    in_range = min <= result and result <= max

    if min <= value and value <= max do
      in_range and result === value
    else
      in_range
    end
  end

  laws "Strings.presence/1" do
    law(presence_idempotent(value),
      ensures: Strings.presence(Strings.presence(value)) === Strings.presence(value),
      proof: ~LEAN"""
      simp only [«presence_idempotent:ensures/1», Elixir.Shoddy.Strings.«presence/1»]
      split <;> simp
      """
    )
  end

  laws "Tagging.reply_with/2" do
    law(reply_with_is_reply(state, reply),
      ensures: Tagging.reply_with(state, reply) === Tagging.reply(reply, state),
      proof: ~LEAN"""
      simp [«reply_with_is_reply:ensures/2», Elixir.Shoddy.Tagging.«reply_with/2»,
        Elixir.Shoddy.Tagging.«reply/2», Elixir.Shoddy.Tagging.«tag/3»]
      """
    )
  end

  laws "Numbers.ceil_div/2" do
    law(ceil_div_is_tight(dividend, divisor),
      requires: is_integer(dividend) and is_integer(divisor) and divisor > 0,
      ensures: ceil_div_bounds(dividend, divisor),
      proof: ~LEAN"""
      cases dividend <;> simp [«ceil_div_is_tight:requires/2»] at requires
      rename_i a
      cases divisor <;> simp at requires
      rename_i b
      have nonzero : b ≠ 0 := by omega
      have notNegative : ¬ b < 0 := by omega
      have identity := Int.tmod_add_tdiv_mul a b
      have upper := Int.tmod_lt_of_pos a requires
      have lower := Int.lt_tmod_of_pos a requires
      have nonnegative : 0 ≤ a → 0 ≤ a.tmod b := Int.tmod_nonneg b
      have nonpositive : a ≤ 0 → a.tmod b ≤ 0 := by
        intro h
        have negated := Int.tmod_nonneg (a := -a) b (by omega)
        simp [Int.neg_tmod] at negated
        omega
      simp [«ceil_div_is_tight:ensures/2», «ceil_div_bounds/2», Elixir.Shoddy.Numbers.«ceil_div/2»,
        Elixir.Integer.«floor_div/2», nonzero, notNegative]
      generalize a.tdiv b = q at *
      generalize a.tmod b = r at *
      by_cases positive : 0 < a <;> by_cases exact : r = 0 <;>
        simp [positive, exact, Erlang.erlang.«xor/2», Int.sub_mul, Int.neg_mul, Int.one_mul] <;>
          omega
      """
    )
  end

  laws "Numbers.clamp/3" do
    # clamp/3 raises ArgumentError for a minimum that is higher than the
    # maximum. The law excludes that case. Lynx does not translate the
    # functions after a cutoff, so the translation stays small.
    cutoff(&ArgumentError.exception/1)
    cutoff(&Kernel.inspect/2)

    law(clamp_stays_in_range(value, min, max),
      requires: is_integer(value) and is_integer(min) and is_integer(max) and min <= max,
      ensures: clamp_in_range(value, min, max),
      proof: ~LEAN"""
      cases value <;> simp [«clamp_stays_in_range:requires/3»] at requires
      rename_i v
      cases min <;> simp at requires
      rename_i lo
      cases max <;> simp at requires
      rename_i hi
      have ordered : ¬ hi < lo := by omega
      simp [«clamp_stays_in_range:ensures/3», «clamp_in_range/3», Elixir.Shoddy.Numbers.«clamp/3»,
        ordered]
      by_cases below : v < lo <;> by_cases above : hi < v <;> by_cases low : lo ≤ v <;>
        by_cases high : v ≤ hi <;> simp [below, above, low, high, requires] <;> omega
      """
    )
  end
end
