defmodule Shoddy.TaggingLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Tagging

  def refused(value, tag) do
    Tagging.tag(value, tag)
    false
  rescue
    FunctionClauseError -> true
  end

  def refused(value, extra, tag) do
    Tagging.tag(value, extra, tag)
    false
  rescue
    FunctionClauseError -> true
  end

  laws "Shoddy.Tagging" do
    law(tag_is_first_and_values_keep_order(value, extra, tag),
      requires: is_atom(tag),
      ensures:
        Tuple.to_list(Tagging.tag(value, tag)) === [tag, value] and
          Tuple.to_list(Tagging.tag(value, extra, tag)) === [tag, value, extra],
      proof: ~LEAN"""
      cases tag <;> simp [«tag_is_first_and_values_keep_order:requires/3»] at requires
      simp [«tag_is_first_and_values_keep_order:ensures/3», Elixir.Shoddy.Tagging.«tag/2»,
        Elixir.Shoddy.Tagging.«tag/3», Erlang.erlang.«tuple_to_list/1»]
      """
    )

    law(tag_refuses_other_term(value, extra, tag),
      requires: not is_atom(tag),
      ensures: refused(value, tag) and refused(value, extra, tag),
      proof: ~LEAN"""
      cases tag
      case atom => simp [«tag_refuses_other_term:requires/3», Erlang.erlang.«not/1»] at requires
      all_goals rfl
      """
    )

    # Each function puts its own name into the tuple as the tag.
    law(name_of_function_is_tag(value, extra),
      ensures:
        [
          Tagging.ok(value),
          Tagging.error(value),
          Tagging.noreply(value),
          Tagging.cont(value),
          Tagging.halt(value),
          Tagging.reply(value),
          Tagging.stop(value),
          Tagging.ok(value, extra),
          Tagging.error(value, extra),
          Tagging.noreply(value, extra),
          Tagging.reply(value, extra),
          Tagging.stop(value, extra)
        ] === [
          {:ok, value},
          {:error, value},
          {:noreply, value},
          {:cont, value},
          {:halt, value},
          {:reply, value},
          {:stop, value},
          {:ok, value, extra},
          {:error, value, extra},
          {:noreply, value, extra},
          {:reply, value, extra},
          {:stop, value, extra}
        ],
      proof: ~LEAN"exact Erlang.erlang.«=:=/2_self» _"
    )

    law(stop_with_is_stop(state, reason),
      ensures: Tagging.stop_with(state, reason) === Tagging.stop(reason, state),
      proof: ~LEAN"exact Erlang.erlang.«=:=/2_self» _"
    )
  end
end
