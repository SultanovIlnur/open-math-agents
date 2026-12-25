import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1

-- Step arxiv-2511.19744.R1.H1.R1.H2.R1.H2.R1.H1: vacuous (n <= 300 and 10^60 < n).

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  exfalso
  have : (300 : ℕ) < 10 ^ 60 := by decide +kernel
  omega
