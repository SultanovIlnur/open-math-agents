import OMAReductions.R_oeis_a375345_R3_H2_R1

-- Step oeis-a375345.R3.H2.R1.H1: finite check: for each k <= 300 and c in {1, 2} with 3k + c odd, the kernel evaluates the fold (at most 971) and checks it is prime.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a375345_R3_H2_R1.H1 := by
  intro k c hk h1 hc hodd
  interval_cases k
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
  · rcases hc with rfl | rfl
    · exact absurd hodd (by decide)
    · decide +kernel
  · rcases hc with rfl | rfl
    · decide +kernel
    · exact absurd hodd (by decide)
