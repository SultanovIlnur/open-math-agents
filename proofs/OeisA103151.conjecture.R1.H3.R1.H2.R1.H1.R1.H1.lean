import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1

-- Step OeisA103151.conjecture.R1.H3.R1.H2.R1.H1.R1.H1: for each prime p <= 300, t = (p^2 - 1)/12; either 6t + 1 or 12t - 7 is prime, or explicit i, j are given (computer search).

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro p t hp hpr ht h6 h12
  interval_cases p
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · norm_num at ht <;> omega
  · norm_num at ht <;> omega
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 10 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 14 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 24 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · have ht' : t = 30 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 44 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 70 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 80 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 114 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 140 := by norm_num at ht; omega
    subst ht'
    exact ⟨6, 134, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 154 := by norm_num at ht; omega
    subst ht'
    exact ⟨10, 144, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 184 := by norm_num at ht; omega
    subst ht'
    exact ⟨5, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 234 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 290 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 310 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 374 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 420 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 444 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 442, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 520 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 574 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 660 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 658, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 784 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 850 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · have ht' : t = 884 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 954 := by norm_num at ht; omega
    subst ht'
    exact ⟨5, 949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 990 := by norm_num at ht; omega
    subst ht'
    exact ⟨6, 984, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1064 := by norm_num at ht; omega
    subst ht'
    exact ⟨5, 1059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1344 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 1341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1430 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1564 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 1562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1610 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1850 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · have ht' : t = 1900 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 1897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2054 := by norm_num at ht; omega
    subst ht'
    exact ⟨5, 2049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2214 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2324 := by norm_num at ht; omega
    subst ht'
    exact ⟨7, 2317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2494 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2670 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 2667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 2730 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 3040 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · have ht' : t = 3104 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 3101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 3234 := by norm_num at ht; omega
    subst ht'
    exact ⟨7, 3227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 3300 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 3710 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 3708, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4144 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 4141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4294 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4370 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4524 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 4522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4760 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 4757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 4840 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 5250 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 5248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 5504 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 5764 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 5762, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 6030 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h12
  · exact absurd hpr (by norm_num)
  · have ht' : t = 6120 := by norm_num at ht; omega
    subst ht'
    exact absurd (by norm_num) h6
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 6394 := by norm_num at ht; omega
    subst ht'
    exact ⟨3, 6391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 6580 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 6578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · have ht' : t = 6674 := by norm_num at ht; omega
    subst ht'
    exact ⟨6, 6668, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · have ht' : t = 7154 := by norm_num at ht; omega
    subst ht'
    exact ⟨2, 7152, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
