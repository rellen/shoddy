defmodule Shoddy.TestsLawsTest do
  # The file laws_test.exs tells how a law operates, and why this module is not
  # async.
  #
  # Lynx examines each schedule of the processes. A receive with a timeout can
  # expire in each schedule in which the awaited message is not in the queue.
  # After an expiry, the functions under test call inspect/1, which Lynx cannot
  # translate. Thus a law with `ensures` covers only the calls that cannot
  # reach the timeout. A law with `reaches` tells that a schedule with the
  # given result exists.
  use ExUnit.Case, async: false
  use Lynx.Case

  alias Shoddy.Tests

  # Returns each message of the mailbox of the caller.
  def messages do
    receive do
      message -> [message | messages()]
    after
      0 -> []
    end
  end

  # Calls kill_and_wait/2 for a process that stopped with the reason
  # :done. The first monitor also sends a :DOWN message for that process.
  def kill_stopped(timeout) do
    {pid, first} = spawn_monitor(fn -> exit(:done) end)
    second = Process.monitor(pid)

    receive do
      {:DOWN, ^second, :process, ^pid, _reason} -> :ok
    end

    result = Tests.kill_and_wait(pid, timeout)

    receive do
      {:DOWN, ^first, :process, ^pid, reason} -> {result, reason, messages()}
    end
  end

  def kill_rejected?(pid, timeout) do
    Tests.kill_and_wait(pid, timeout)
    false
  rescue
    FunctionClauseError -> true
  end

  def await_rejected?(pid, timeout) do
    Tests.await_down(pid, timeout)
    false
  rescue
    FunctionClauseError -> true
  end

  # Calls each function with the timeout for a live process, and then tells the
  # process to stop. A signal :kill changes the exit reason, and a monitor
  # that remains sends a message to the caller.
  def use_timeout(timeout) do
    pid = spawn(fn -> receive(do: (:stop -> :ok)) end)
    rejected = kill_rejected?(pid, timeout) and await_rejected?(pid, timeout)
    ref = Process.monitor(pid)
    send(pid, :stop)

    receive do
      {:DOWN, ^ref, :process, ^pid, reason} -> {rejected, reason, messages()}
    end
  end

  # Starts a process that traps exits and then calls kill_and_wait/2 for
  # itself. Returns its exit reason, and the messages that it sent after the
  # call.
  def kill_self do
    parent = self()

    {pid, ref} =
      spawn_monitor(fn ->
        Process.flag(:trap_exit, true)
        send(parent, Tests.kill_and_wait(self()))
      end)

    receive do
      {:DOWN, ^ref, :process, ^pid, reason} -> {reason, messages()}
    end
  end

  def await_exit(value), do: Tests.await_down(spawn(fn -> exit({:stop, value}) end))

  def kill_process_that_traps_exits do
    parent = self()

    pid =
      spawn(fn ->
        Process.flag(:trap_exit, true)
        send(parent, :ready)
        receive(do: (:stop -> :ok))
      end)

    receive do
      :ready -> {Tests.kill_and_wait(pid), Process.alive?(pid)}
    end
  end

  # Returns the exit reason of a process that calls kill_and_wait/2 for a
  # process with a link to it.
  def kill_linked_process do
    {pid, ref} =
      spawn_monitor(fn ->
        Tests.kill_and_wait(spawn_link(fn -> receive(do: (:stop -> :ok)) end))
      end)

    receive do
      {:DOWN, ^ref, :process, ^pid, reason} -> reason
    end
  end

  @tag timeout: 300_000
  laws "kill_and_wait and await_down" do
    cutoff(&Kernel.inspect/1)
    cutoff(&String.Chars.to_string/1)
    cutoff(&ExUnit.AssertionError.exception/1)

    # The result is :noproc also for a timeout of 0. The other messages stay in the
    # mailbox, and the function leaves no message there.
    law(kill_and_wait_returns_noproc_for_stopped_process(timeout),
      requires: timeout in 0..4_294_967_295,
      ensures: kill_stopped(timeout) === {:noproc, :done, []},
      proof: ~LEAN"""
      have checked : ∀ value, value = .integer 0 ∨ value = .integer 1 → ∃ depth, Lynx.concurrent
          (Lynx.apply «kill_and_wait_returns_noproc_for_stopped_process:ensures/1»
            Erlang.program.fun_table depth value) (.ok Lynx.Term.true) := by
        rintro value (rfl | rfl) <;> lynx_check
      cases timeout <;> simp [«kill_and_wait_returns_noproc_for_stopped_process:requires/1»] at requires
      rename_i n
      obtain ⟨low, high⟩ := requires
      by_cases zero : n = 0
      · exact checked _ (.inl (by rw [zero]))
      · obtain ⟨depth, checked⟩ := checked _ (.inr rfl)
        have notNegative : ¬ n < 0 := by omega
        have notAbove : ¬ 4294967295 < n := by omega
        have same : ∀ dispatch pid, Elixir.Shoddy.Tests.«kill_and_wait/2» dispatch pid (.integer n) =
            Elixir.Shoddy.Tests.«kill_and_wait/2» dispatch pid (.integer 1) := by
          intro dispatch pid
          simp [Elixir.Shoddy.Tests.«kill_and_wait/2», Elixir.Shoddy.Tests.«await_down/3»,
            Lynx.Result.receiveWith, Lynx.ReceiveTimeout.ofTerm, Elixir.Kernel.«inspect/1»,
            Lynx.Except.cutoff, low, high, zero, notNegative, notAbove]
        refine ⟨depth, ?_⟩
        simpa only [Lynx.apply, «kill_and_wait_returns_noproc_for_stopped_process:ensures/1»,
          «kill_stopped/1», same] using checked
      """
    )

    law(wrong_timeout_has_no_effect(timeout),
      requires: timeout not in 0..4_294_967_295,
      ensures: use_timeout(timeout) === {true, :normal, []},
      proof: ~LEAN"""
      obtain ⟨depth, checked⟩ : ∃ depth, Lynx.concurrent (Lynx.apply «wrong_timeout_has_no_effect:ensures/1»
          Erlang.program.fun_table depth (.integer (-1))) (.ok Lynx.Term.true) := by
        lynx_check
      have outside : ∀ n : Int, timeout = .integer n → 0 ≤ n → ¬ n ≤ 4294967295 := by
        clear checked
        rintro n rfl low high
        have notAbove : ¬ 4294967295 < n := by omega
        simp [«wrong_timeout_has_no_effect:requires/1», low, notAbove] at requires
      have kill : ∀ dispatch pid, Elixir.Shoddy.Tests.«kill_and_wait/2» dispatch pid timeout =
          .error (.error (.atom "function_clause")) := by
        clear checked
        intro dispatch pid
        cases pid <;> cases timeout <;> try (simp [Elixir.Shoddy.Tests.«kill_and_wait/2»]; done)
        rename_i n
        by_cases low : 0 ≤ n
        · simp [Elixir.Shoddy.Tests.«kill_and_wait/2», low, outside n rfl low]
        · simp [Elixir.Shoddy.Tests.«kill_and_wait/2», low]
      have await : ∀ dispatch pid, Elixir.Shoddy.Tests.«await_down/2» dispatch pid timeout =
          .error (.error (.atom "function_clause")) := by
        clear checked
        intro dispatch pid
        cases pid <;> cases timeout <;> try (simp [Elixir.Shoddy.Tests.«await_down/2»]; done)
        rename_i n
        by_cases low : 0 ≤ n
        · simp [Elixir.Shoddy.Tests.«await_down/2», low, outside n rfl low]
        · simp [Elixir.Shoddy.Tests.«await_down/2», low]
      have same : ∀ dispatch pid,
          «kill_rejected?/2» dispatch pid timeout = «kill_rejected?/2» dispatch pid (.integer (-1)) ∧
            «await_rejected?/2» dispatch pid timeout = «await_rejected?/2» dispatch pid (.integer (-1)) := by
        intro dispatch pid
        unfold «kill_rejected?/2» «await_rejected?/2»
        rw [kill, await]
        cases pid <;> exact ⟨rfl, rfl⟩
      refine ⟨depth, ?_⟩
      simpa only [Lynx.apply, «wrong_timeout_has_no_effect:ensures/1», «use_timeout/1», same] using checked
      """
    )

    # A process cannot trap the signal :kill, so the call does not return.
    law(kill_and_wait_stops_caller_for_its_own_pid,
      ensures: kill_self() === {:killed, []},
      proof: ~LEAN"""
      lynx_check
      """
    )

    law(await_down_can_return_exit_reason(value),
      reaches: await_exit(value) === {:stop, value},
      proof: ~LEAN"""
      have same : Lynx.Outcome.isTrue (.ok (if Lynx.Term.equalExact
          (Lynx.Term.fuel (.tuple #[.atom "stop", value]) (.tuple #[.atom "stop", value]))
          (.tuple #[.atom "stop", value]) (.tuple #[.atom "stop", value]) then .true else .false)) =
          Bool.true := by
        simp [Lynx.Outcome.isTrue]
      refine ⟨4, Lynx.reachable_of_schedule _ Lynx.Outcome.isTrue (fun _ _ => 0)
        (schedule := [0, 0, 0, 2, 2, 1, 1, 0, 0, 0]) ?_ fun _ => Lynx.Outcome.eq_of_isTrue⟩
      -- The elaborator is too slow for this step, so only the kernel examines it.
      run_tac Lean.Elab.Tactic.withMainContext do
        (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.getLocalDeclFromUserName `same).toExpr
      """
    )

    law(kill_and_wait_can_stop_process_that_traps_exits,
      reaches: kill_process_that_traps_exits() === {:killed, false},
      proof: ~LEAN"""
      lynx_check
      """
    )

    law(kill_and_wait_can_stop_linked_caller,
      reaches: kill_linked_process() === :killed,
      proof: ~LEAN"""
      lynx_check
      """
    )
  end
end
