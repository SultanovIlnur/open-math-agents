import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3.H2.R1.H1: for each n ≤ 300 with n % 4 = 2 an explicit l with
-- n - 2^l squarefree (found by a computer search; squarefreeness checked by decide +kernel).

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1.H1 := by
  intro n h1 h2 _
  interval_cases n
  · omega
  · omega
  · exact ⟨1, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨5, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨13, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨17, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨21, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨22, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨29, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨33, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨37, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨41, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨42, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨46, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨53, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨57, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨61, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨65, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨69, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨73, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨77, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨78, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨85, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨89, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨93, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨97, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨101, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨105, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨109, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨113, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨114, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨118, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨122, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨129, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨133, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨137, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨141, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨145, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨149, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨146, 3, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨157, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨161, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨165, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨166, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨173, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨177, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨181, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨185, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨186, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨193, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨197, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨201, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨205, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨209, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨213, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨217, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨221, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨222, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨229, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨233, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨237, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨241, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨238, 3, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨249, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨253, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨257, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨258, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨265, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨269, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨273, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨277, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨281, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨285, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨286, 2, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨293, 0, by decide +kernel, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨290, 3, by decide +kernel, by norm_num⟩
  · omega
  · omega
