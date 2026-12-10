
namespace ExitPoolCoreLifted

theorem omir_identity_bound :
    omirSha256 = "23f2f03afed540f668746ffba367ccc3385c09a130e896282f6e823b575ed620" := rfl

-- Theorem 1: Lifted OSC1IR pc_cost (fn_0) computes exact weighted telemetry cost with zero traps.
theorem pc_cost_exact (st : State) (act lat errs : UInt64) :
    (fn_0 8 st act lat errs).1 = st ∧
    (fn_0 8 st act lat errs).2 = act * UInt64.ofNat 1000 + lat + errs * UInt64.ofNat 5000 := by
  simp [fn_0, fn_0_exec, envSet]

-- Theorem 2: Lifted OSC1IR pc_admit (fn_1) enforces strict backpressure boundary active < cap.
theorem pc_admit_exact_boundary (st : State) (active cap : UInt64) :
    (fn_1 8 st active cap).1 = st ∧
    (fn_1 8 st active cap).2 = if active < cap then 1 else 0 := by
  simp only [fn_1, fn_1_exec, envSet, b2u, u2b]
  by_cases h : active < cap <;> simp [h]

-- Theorem 3: Lifted OSC1IR pc_inc_active (fn_2) is trap-free and exact for all valid pool sizes <= 64.
theorem pc_inc_active_safe_and_exact (st : State) (bi : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_2 8 st bi).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_2 8 st bi).1.mem 1 bi.toNat = st.mem 1 bi.toNat + 1 ∧
      (fn_2 8 st bi).1.mem 0 2 = st.mem 0 2 + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_2 8 st bi).1 = st) := by
  simp only [fn_2, fn_2_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    simp [h, hnot]
  · simp [h]

-- Theorem 4: Lifted OSC1IR pc_dec_active (fn_3) is trap-free and saturates cleanly at 0 (zero underflow).
theorem pc_dec_active_saturating_no_underflow (st : State) (bi : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_3 16 st bi).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_3 16 st bi).1.mem 1 bi.toNat =
        if st.mem 1 bi.toNat > 0 then st.mem 1 bi.toNat - 1 else 0) ∧
    (¬ bi < st.mem 0 0 → (fn_3 16 st bi).1 = st) := by
  simp only [fn_3, fn_3_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    by_cases hv : (0 : UInt64) < st.mem 1 bi.toNat
    · by_cases hg : (0 : UInt64) < st.mem 0 2 <;> simp [h, hnot, hv, hg]
    · have hz : st.mem 1 bi.toNat = 0 := by
        have hle : st.mem 1 bi.toNat ≤ 0 := UInt64.not_lt.mp hv
        exact UInt64.le_antisymm hle UInt64.zero_le
      by_cases hg : (0 : UInt64) < st.mem 0 2 <;> simp [h, hnot, hg, hz]
  · simp [h]

-- Theorem 5: Lifted OSC1IR pc_mark_down (fn_4) sets exact 5s backoff and increments error streak, trap-free.
theorem pc_mark_down_exact_backoff (st : State) (bi now : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_4 16 st bi now).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_4 16 st bi now).1.mem 2 bi.toNat = now + 5 ∧
      (fn_4 16 st bi now).1.mem 4 bi.toNat = st.mem 4 bi.toNat + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_4 16 st bi now).1 = st) := by
  simp only [fn_4, fn_4_exec, envSet, State.load, State.store, globLen, b2u, u2b]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    simp [h, hnot]
  · simp [h]

-- Theorem 6: Lifted OSC1IR pc_record_sample (fn_5) updates EWMA latency and decays/bumps error streak, trap-free.
theorem pc_record_sample_ewma_exact (st : State) (bi lat_us ok : UInt64)
    (hnb : (st.mem 0 0).toNat ≤ 64) :
    (fn_5 16 st bi lat_us ok).1.trapped = st.trapped ∧
    (bi < st.mem 0 0 →
      (fn_5 16 st bi lat_us ok).1.mem 3 bi.toNat =
        (st.mem 3 bi.toNat * 3 + lat_us) / 4 ∧
      (fn_5 16 st bi lat_us ok).1.mem 4 bi.toNat =
        if ok = 1 then st.mem 4 bi.toNat / 2 else st.mem 4 bi.toNat + 1) ∧
    (¬ bi < st.mem 0 0 → (fn_5 16 st bi lat_us ok).1 = st) := by
  simp only [fn_5, fn_5_exec, envSet, State.load, State.store, globLen, b2u, u2b, udiv]
  by_cases h : bi < st.mem 0 0
  · have hlt : bi.toNat < 64 := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp h) hnb
    have hnot : ¬ (64 < bi.toNat + 1) := by omega
    by_cases hok : ok = 1 <;> simp [h, hnot, hok]
  · simp [h]

-- Theorem 7: Lifted OSC1IR pc_pick (fn_6) on empty pool returns 0 with zero trap.
theorem pc_pick_empty_safe (st : State) (now : UInt64) (h0 : st.mem 0 0 = 0) :
    (fn_6 32 st now).1 = st ∧ (fn_6 32 st now).2 = 0 := by
  simp [fn_6, fn_6_exec, envSet, State.load, b2u, u2b, h0]

-- Theorem 8: Lifted OSC1IR pc_pick (fn_6) closed-loop telemetry preference & lossless all-down recovery.
theorem pc_pick_telemetry_and_failover :
    let st0 : State := { mem := fun g i =>
      if g = 0 ∧ i = 0 then 3
      else if g = 3 ∧ i = 0 then 900
      else if g = 3 ∧ i = 1 then 200
      else if g = 3 ∧ i = 2 then 600
      else 0 }
    let r1 := fn_6 128 st0 50
    let stDown : State := { mem := fun g i =>
      if g = 0 ∧ i = 0 then 3
      else if g = 0 ∧ i = 1 then 2
      else if g = 2 ∧ i < 3 then 80
      else 0 }
    let r2 := fn_6 128 stDown 50
    r1.1.trapped = 0 ∧ r1.2 = 1 ∧
    r2.1.trapped = 0 ∧ r2.2 = 2 ∧
    r2.1.mem 2 0 = 0 ∧ r2.1.mem 2 1 = 0 ∧ r2.1.mem 2 2 = 0 := by
  decide

-- Broken-model negative controls (non-vacuity proofs: deliberately defective models are refuted by Lean 4)
def broken_admit_le (active cap : UInt64) : UInt64 := if active ≤ cap then 1 else 0
def broken_dec_wrap (v : UInt64) : UInt64 := v - 1

theorem neg_control_broken_admit_refuted :
    ∃ active cap : UInt64, broken_admit_le active cap ≠ (if active < cap then 1 else 0) :=
  ⟨1, 1, by decide⟩

theorem neg_control_broken_dec_underflows :
    broken_dec_wrap 0 ≠ 0 := by decide

#print axioms omir_identity_bound
#print axioms pc_cost_exact
#print axioms pc_admit_exact_boundary
#print axioms pc_inc_active_safe_and_exact
#print axioms pc_dec_active_saturating_no_underflow
#print axioms pc_mark_down_exact_backoff
#print axioms pc_record_sample_ewma_exact
#print axioms pc_pick_empty_safe
#print axioms pc_pick_telemetry_and_failover
#print axioms neg_control_broken_admit_refuted
#print axioms neg_control_broken_dec_underflows

end ExitPoolCoreLifted
