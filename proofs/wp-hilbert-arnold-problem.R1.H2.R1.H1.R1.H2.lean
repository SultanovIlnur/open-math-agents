import OMAReductions.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1

-- Step wp-hilbert-arnold-problem.R1.H2.R1.H1.R1.H2: vacuous. The first two hypotheses are contradictory bounds on the same variable.

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H2_R1_H1_R1.H2 := by
  intro v h1 h2
  exfalso
  omega
