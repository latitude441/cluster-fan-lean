/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Steps.A3easy
public import Library.Steps.A3poly
public import Library.Steps.Brchart
public import Library.Steps.Clbound
public import Library.Steps.Clhalf
public import Library.Steps.Clhreal
public import Library.Steps.Clmfd
public import Library.Steps.Clnum
public import Library.Steps.Clockcoef
public import Library.Steps.Clorth
public import Library.Steps.Clslice2
public import Library.Steps.Clsol
public import Library.Steps.Conj86full
public import Library.Steps.E4ab
public import Library.Steps.Exa3
public import Library.Steps.Exa3orb
public import Library.Steps.Fanatypea
public import Library.Steps.Fanb3h
public import Library.Steps.Fanbru
public import Library.Steps.Fanchar
public import Library.Steps.Fancomp
public import Library.Steps.Fancone
public import Library.Steps.Fancor
public import Library.Steps.Fancount
public import Library.Steps.Fancutf
public import Library.Steps.Fancuts
public import Library.Steps.Fandet
public import Library.Steps.Fandih
public import Library.Steps.Fanelem
public import Library.Steps.Fanend
public import Library.Steps.Faneqk
public import Library.Steps.Fanex
public import Library.Steps.Fanexb
public import Library.Steps.Fanfix
public import Library.Steps.Fanflip
public import Library.Steps.Fangapa
public import Library.Steps.Fangapb
public import Library.Steps.Fangapbx
public import Library.Steps.Fanind
public import Library.Steps.Fanjoin
public import Library.Steps.Fanlink
public import Library.Steps.Fanlinkd
public import Library.Steps.Fanmone
public import Library.Steps.Fanmrev
public import Library.Steps.Fanmtr
public import Library.Steps.Fanpairs
public import Library.Steps.Fanperm
public import Library.Steps.Fanperron
public import Library.Steps.FanPhaseB
public import Library.Steps.Fanplace
public import Library.Steps.Fanrad
public import Library.Steps.Fanreal
public import Library.Steps.Fanred
public import Library.Steps.Fanrest
public import Library.Steps.Fanrs
public import Library.Steps.Fanstartall
public import Library.Steps.Fanthm2
public import Library.Steps.Fanthm3
public import Library.Steps.Fantight
public import Library.Steps.FanTimes
public import Library.Steps.Fantrans
public import Library.Steps.Fantrunc
public import Library.Steps.Fantwo
public import Library.Steps.Fanuniq
public import Library.Steps.Fanwedge
public import Library.Steps.Fanweight
public import Library.Steps.Fanzeta
public import Library.Steps.Fcjoinb
public import Library.Steps.Fcjoinc
public import Library.Steps.Fcjoind
public import Library.Steps.Fcjoine
public import Library.Steps.Flevm
public import Library.Steps.Fliso1
public import Library.Steps.Fliso2
public import Library.Steps.Fliso3
public import Library.Steps.Fliso4
public import Library.Steps.Fliso5
public import Library.Steps.Fliso6
public import Library.Steps.Fliso7
public import Library.Steps.Fliso8
public import Library.Steps.Fljoinw
public import Library.Steps.Ftcox
public import Library.Steps.Ftcut
public import Library.Steps.Ftdih
public import Library.Steps.Fussarm
public import Library.Steps.Fussfan
public import Library.Steps.Fussi2
public import Library.Steps.Fusslem
public import Library.Steps.Fussnp
public import Library.Steps.Fussray
public import Library.Steps.Geoneglink
public import Library.Steps.Hola1
public import Library.Steps.Holall
public import Library.Steps.Join3b
public import Library.Steps.Join68
public import Library.Steps.L80sgn
public import Library.Steps.L85real
public import Library.Steps.L90sph
public import Library.Steps.Linkd
public import Library.Steps.Linkfull
public import Library.Steps.Linkg
public import Library.Steps.Linkone
public import Library.Steps.Mlweak
public import Library.Steps.Moallpairs
public import Library.Steps.Moorders
public import Library.Steps.Ncfull
public import Library.Steps.Onemapone
public import Library.Steps.P1c
public import Library.Steps.P3ht
public import Library.Steps.P3p214n
public import Library.Steps.P4nfeven
public import Library.Steps.P4r61
public import Library.Steps.P6l25
public import Library.Steps.P7refl
public import Library.Steps.Phaselaw
public import Library.Steps.Plsph
public import Library.Steps.Plsphw
public import Library.Steps.Qpoint
public import Library.Steps.Qrank
public import Library.Steps.Reflhcm
public import Library.Steps.Reflx
public import Library.Steps.Rem1
public import Library.Steps.Rem8
public import Library.Steps.Rothty
public import Library.Steps.Rotlev
public import Library.Steps.Rotlinks
public import Library.Steps.Rowdim4
public import Library.Steps.Sec9x
public import Library.Steps.Sxflat
public import Library.Steps.Sympoly
public import Library.Steps.Twlev
public import Library.Steps.Twrot
public import Library.Steps.Vi1step
public import Library.Steps.Viii10a
public import Library.Steps.Viii10b
public import Library.Steps.Viii10c
public import Library.Steps.Viii11c
public import Library.Steps.Viii11j
public import Library.Steps.Viii11m
public import Library.Steps.Viii1step
public import Library.Steps.Viii91
public import Library.Steps.Viii93u

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The numbered statements

The statements of the paper *The sign law of cluster pairs and the doubled cluster fan*, in the order of the paper. The name of a theorem gives the printed number. A statement
that has several assertions can have several theorems here; `CORRESPONDENCE.md` gives the printed text beside them. The proofs are in the modules of `Library`.
The theorems of three modules that cannot be imported together with these are in `Separate.lean`.
-/

namespace ClusterFan

/-- Main Theorem, part 1 of 4. -/
theorem Main_Theorem_a : FANGAPB.MAIN1 :=
  FANGAPB.unitProof_FANGAPB.2.1

/-- Main Theorem, part 2 of 4. -/
theorem Main_Theorem_b : REFLX.MAIN2 :=
  REFLX.unitProof_REFLX.1

/-- Main Theorem, part 3 of 4. -/
theorem Main_Theorem_c : FANDIH.UNIT_FANDIH :=
  FANDIH.unitProof_FANDIH

/-- Main Theorem, part 4 of 4. -/
theorem Main_Theorem_d : ROTHTY.ROWS :=
  ROTHTY.unitProof_ROTHTY.2.1

/-- Theorem A (sign law). -/
theorem Theorem_A : FANDET.UNIT_FANDET :=
  FANDET.unitProof_FANDET

/-- Theorem B (doubled cluster fan), part 1 of 4. -/
theorem Theorem_B_a : FANCOUNT.UNIT_FANCOUNT :=
  FANCOUNT.unitProof_FANCOUNT

/-- Theorem B (doubled cluster fan), part 2 of 4. -/
theorem Theorem_B_b : FANPAIRS.CLASSES :=
  FANPAIRS.unitProof_FANPAIRS.1

/-- Theorem B (doubled cluster fan), part 3 of 4. -/
theorem Theorem_B_c : FANLINK.UNIT_FANLINK :=
  FANLINK.unitProof_FANLINK

/-- Theorem B (doubled cluster fan), part 4 of 4. -/
theorem Theorem_B_d : FANZETA.UNIT_FANZETA :=
  FANZETA.unitProof_FANZETA

/-- Theorem C (reflections). -/
theorem Theorem_C : FANJOIN.THMC :=
  FANJOIN.unitProof_FANJOIN.2.1

/-- Theorem D (rotations), part 1 of 2. -/
theorem Theorem_D_a : FANGAPB.THMD :=
  FANGAPB.unitProof_FANGAPB.2.2.1

/-- Theorem D (rotations), part 2 of 2. -/
theorem Theorem_D_b : ROTHTY.ROWS :=
  ROTHTY.unitProof_ROTHTY.2.1

/-- Lemma 2.1. -/
theorem Lemma_2_1 : FANPLACE.LEMN :=
  FANPLACE.unitProof_FANPLACE.2.1

/-- Lemma 2.4. -/
theorem Lemma_2_4 : FANJOIN.LEM24 :=
  FANJOIN.unitProof_FANJOIN.2.2.1

/-- Theorem 2.5 (the cluster fan). -/
theorem Theorem_2_5 : FANREST.FAN :=
  FANREST.unitProof_FANREST.1

/-- Lemma 2.6. -/
theorem Lemma_2_6 : FANPLACE.TRI :=
  FANPLACE.unitProof_FANPLACE.2.2.2.2.1

/-- Lemma 3.1. Here: the clause `L31` of this theorem. -/
theorem Lemma_3_1 : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Lemma 3.2 (cut formula), part 1 of 2. -/
theorem Lemma_3_2_a : FANCUTF.UNIT_FANCUTF :=
  FANCUTF.unitProof_FANCUTF

/-- Lemma 3.2 (cut formula), part 2 of 2. -/
theorem Lemma_3_2_b : FANBRU.SUBWORD :=
  FANBRU.unitProof_FANBRU.2

/-- Lemma 3.3. -/
theorem Lemma_3_3 : FANBRU.BRUHAT :=
  FANBRU.unitProof_FANBRU.1

/-- Proposition 3.4 (truncation). -/
theorem Proposition_3_4 : FANTRUNC.UNIT_FANTRUNC :=
  FANTRUNC.unitProof_FANTRUNC

/-- Lemma 3.5. Here: the clause `L35` of this theorem. -/
theorem Lemma_3_5 : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Theorem 3.6, part 1 of 2. -/
theorem Theorem_3_6_a : FANTRANS.UNIT_FANTRANS :=
  FANTRANS.unitProof_FANTRANS

/-- Theorem 3.6, part 2 of 2. -/
theorem Theorem_3_6_b : FANTWO.UNIT_FANTWO :=
  FANTWO.unitProof_FANTWO

/-- Corollary 3.7. -/
theorem Corollary_3_7 : FANTWO.UNIT_FANTWO :=
  FANTWO.unitProof_FANTWO

/-- Lemma 3.8. -/
theorem Lemma_3_8 : FANTWO.UNIT_FANTWO :=
  FANTWO.unitProof_FANTWO

/-- Lemma 3.9. -/
theorem Lemma_3_9 : FANTWO.UNIT_FANTWO :=
  FANTWO.unitProof_FANTWO

/-- Proposition 3.10. -/
theorem Proposition_3_10 : FANCHAR.UNIT_FANCHAR :=
  FANCHAR.unitProof_FANCHAR

/-- Corollary 3.11, part 1 of 2. -/
theorem Corollary_3_11_a : FANTWO.UNIT_FANTWO :=
  FANTWO.unitProof_FANTWO

/-- Corollary 3.11, part 2 of 2. -/
theorem Corollary_3_11_b : FANDET.UNIT_FANDET :=
  FANDET.unitProof_FANDET

/-- Lemma 3.12, part 1 of 2. Here: the clause `L313` of this theorem. -/
theorem Lemma_3_12_a : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Lemma 3.12, part 2 of 2. -/
theorem Lemma_3_12_b : FANFLIP.UNIT_FANFLIP :=
  FANFLIP.unitProof_FANFLIP

/-- Proposition 3.13. Here: the clause `L313` of this theorem. -/
theorem Proposition_3_13 : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Theorem 3.14. -/
theorem Theorem_3_14 : FANDET.UNIT_FANDET :=
  FANDET.unitProof_FANDET

/-- Lemma 4.1, part 1 of 2. -/
theorem Lemma_4_1_a : FANPLACE.CANON :=
  FANPLACE.unitProof_FANPLACE.2.2.2.2.2.1

/-- Lemma 4.1, part 2 of 2. -/
theorem Lemma_4_1_b : FANCONE.UNIQUE :=
  FANCONE.unitProof_FANCONE.1

/-- Lemma 4.2. -/
theorem Lemma_4_2 : FANCONE.SUBLINEAR :=
  FANCONE.unitProof_FANCONE.2.1

/-- Proposition 4.3, part 1 of 3. -/
theorem Proposition_4_3_a : FCJOINE.CHAR :=
  FCJOINE.unitProof_FCJOINE.1

/-- Proposition 4.3, part 2 of 3. -/
theorem Proposition_4_3_b : FANCHAR.UNIT_FANCHAR :=
  FANCHAR.unitProof_FANCHAR

/-- Proposition 4.3, part 3 of 3. -/
theorem Proposition_4_3_c : FANELEM.UNIT_FANELEM :=
  FANELEM.unitProof_FANELEM

/-- Lemma 4.4, part 1 of 3. -/
theorem Lemma_4_4_a : FCJOINE.CUTOPS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.1

/-- Lemma 4.4, part 2 of 3. -/
theorem Lemma_4_4_b : FANCONE.COORD :=
  FANCONE.unitProof_FANCONE.2.2.1

/-- Lemma 4.4, part 3 of 3. -/
theorem Lemma_4_4_c : FANCUTS.OPS :=
  FANCUTS.unitProof_FANCUTS.2.1

/-- Lemma 4.6. -/
theorem Lemma_4_6 : FANCUTS.XINV :=
  FANCUTS.unitProof_FANCUTS.2.2.1

/-- Lemma 4.7, part 1 of 3. -/
theorem Lemma_4_7_a : FCJOINE.CUTOPS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.1

/-- Lemma 4.7, part 2 of 3. -/
theorem Lemma_4_7_b : FANCONE.ENDS :=
  FANCONE.unitProof_FANCONE.2.2.2.1

/-- Lemma 4.7, part 3 of 3. -/
theorem Lemma_4_7_c : FANCUTS.UNIT_FANCUTS :=
  FANCUTS.unitProof_FANCUTS

/-- Proposition 4.8, part 1 of 3. -/
theorem Proposition_4_8_a : FCJOINE.CUTOPS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.1

/-- Proposition 4.8, part 2 of 3. -/
theorem Proposition_4_8_b : FANCONE.CONES :=
  FANCONE.unitProof_FANCONE.2.2.2.2.1

/-- Proposition 4.8, part 3 of 3. -/
theorem Proposition_4_8_c : FANCUTS.UNIT_FANCUTS :=
  FANCUTS.unitProof_FANCUTS

/-- Lemma 4.9. -/
theorem Lemma_4_9 : FANCUTS.SPAN :=
  FANCUTS.unitProof_FANCUTS.2.2.2

/-- Lemma 4.10. -/
theorem Lemma_4_10 : FANPERRON.UNIT_FANPERRON :=
  FANPERRON.unitProof_FANPERRON

/-- Lemma 4.11. -/
theorem Lemma_4_11 : FANWEIGHT.RATIO :=
  FANWEIGHT.unitProof_FANWEIGHT.1

/-- Lemma 4.12. -/
theorem Lemma_4_12 : FANPLACE.REMOVE :=
  FANPLACE.unitProof_FANPLACE.2.2.2.2.2.2

/-- Lemma 4.13. -/
theorem Lemma_4_13 : FANWEIGHT.MONOTONE :=
  FANWEIGHT.unitProof_FANWEIGHT.2.2.2

/-- Proposition 4.14, part 1 of 3. -/
theorem Proposition_4_14_a : FCJOINE.CUTOPS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.1

/-- Proposition 4.14, part 2 of 3. -/
theorem Proposition_4_14_b : FANCONE.CONTRACT :=
  FANCONE.unitProof_FANCONE.2.2.2.2.2

/-- Proposition 4.14, part 3 of 3. -/
theorem Proposition_4_14_c : FANCUTS.UNIT_FANCUTS :=
  FANCUTS.unitProof_FANCUTS

/-- Theorem 4.15, part 1 of 3. -/
theorem Theorem_4_15_a : FCJOINE.CHAR :=
  FCJOINE.unitProof_FCJOINE.1

/-- Theorem 4.15, part 2 of 3. -/
theorem Theorem_4_15_b : FANCHAR.UNIT_FANCHAR :=
  FANCHAR.unitProof_FANCHAR

/-- Theorem 4.15, part 3 of 3. -/
theorem Theorem_4_15_c : FANELEM.UNIT_FANELEM :=
  FANELEM.unitProof_FANELEM

/-- Remark 4.16, part 1 of 4. -/
theorem Remark_4_16_a : FCJOINE.KAPPA :=
  FCJOINE.unitProof_FCJOINE.2.1

/-- Remark 4.16, part 2 of 4. -/
theorem Remark_4_16_b : FANREST.RADIUS :=
  FANREST.unitProof_FANREST.2.1

/-- Remark 4.16, part 3 of 4. -/
theorem Remark_4_16_c : FANCHAR.UNIT_FANCHAR :=
  FANCHAR.unitProof_FANCHAR

/-- Remark 4.16, part 4 of 4. -/
theorem Remark_4_16_d : FANELEM.UNIT_FANELEM :=
  FANELEM.unitProof_FANELEM

/-- Theorem 4.17 (sign law with a phase). -/
theorem Theorem_4_17 : PHASELAW.UNIT_PHASELAW :=
  PHASELAW.unitProof_PHASELAW

/-- Proposition 4.18. -/
theorem Proposition_4_18 : FTCUT.UNIT_FTCUT :=
  FTCUT.unitProof_FTCUT

/-- Corollary 4.19. -/
theorem Corollary_4_19 : CLOCKCOEF.UNIT_CLOCKCOEF :=
  CLOCKCOEF.unitProof_CLOCKCOEF

/-- Lemma 5.1, part 1 of 2. -/
theorem Lemma_5_1_a : FANPAIRS.CLASSES :=
  FANPAIRS.unitProof_FANPAIRS.1

/-- Lemma 5.1, part 2 of 2. -/
theorem Lemma_5_1_b : FANJOIN.NOTATION :=
  FANJOIN.unitProof_FANJOIN.1

/-- Lemma 5.2. -/
theorem Lemma_5_2 : FANLINK.UNIT_FANLINK :=
  FANLINK.unitProof_FANLINK

/-- Proposition 5.3. -/
theorem Proposition_5_3 : FANPAIRS.PAIRS :=
  FANPAIRS.unitProof_FANPAIRS.2.1

/-- Proposition 5.4. -/
theorem Proposition_5_4 : FANPAIRS.DET :=
  FANPAIRS.unitProof_FANPAIRS.2.2.1

/-- Proposition 5.5. -/
theorem Proposition_5_5 : FANPAIRS.WALLS :=
  FANPAIRS.unitProof_FANPAIRS.2.2.2.1

/-- Lemma 5.6. -/
theorem Lemma_5_6 : FANPAIRS.POINTED :=
  FANPAIRS.unitProof_FANPAIRS.2.2.2.2

/-- Lemma 5.7. -/
theorem Lemma_5_7 : FANREAL.UNIT_FANREAL :=
  FANREAL.unitProof_FANREAL

/-- Lemma 5.8, part 1 of 3. Here: the clause `L58` of this theorem. -/
theorem Lemma_5_8_a : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Lemma 5.8, part 2 of 3. -/
theorem Lemma_5_8_b : FANRS.UNIT_FANRS :=
  FANRS.unitProof_FANRS

/-- Lemma 5.8, part 3 of 3. -/
theorem Lemma_5_8_c : REM8.DIH1 :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.1

/-- Remark 5.9, part 1 of 8. -/
theorem Remark_5_9_a : P7REFL.UNIT_P7REFL :=
  P7REFL.unitProof_P7REFL

/-- Remark 5.9, part 2 of 8. -/
theorem Remark_5_9_b : FANJOIN.NOTATION :=
  FANJOIN.unitProof_FANJOIN.1

/-- Remark 5.9, part 3 of 8. -/
theorem Remark_5_9_c : FLJOINW.JVREM :=
  FLJOINW.unitProof_FLJOINW.2

/-- Remark 5.9, part 4 of 8. -/
theorem Remark_5_9_d : P4R61.UNIT_P4R61 :=
  P4R61.unitProof_P4R61

/-- Remark 5.9, part 5 of 8. -/
theorem Remark_5_9_e : P1C.FLIB :=
  P1C.unitProof_P1C.2

/-- Remark 5.9, part 6 of 8. -/
theorem Remark_5_9_f : P3P214N.UNIT_P3P214N :=
  P3P214N.unitProof_P3P214N

/-- Remark 5.9, part 7 of 8. -/
theorem Remark_5_9_g : FCJOINE.UNIT_FCJOINE :=
  FCJOINE.unitProof_FCJOINE

/-- Remark 5.9, part 8 of 8. -/
theorem Remark_5_9_h : REM8.UNIT_REM8 :=
  REM8.unitProof_REM8

/-- Corollary 5.10. -/
theorem Corollary_5_10 : FANREAL.UNIT_FANREAL :=
  FANREAL.unitProof_FANREAL

/-- Lemma 6.1. -/
theorem Lemma_6_1 : FANFIX.UNIT_FANFIX :=
  FANFIX.unitProof_FANFIX

/-- Proposition 6.2. -/
theorem Proposition_6_2 : FANGAPA.P62 :=
  FANGAPA.unitProof_FANGAPA.1

/-- Theorem 6.3, part 1 of 3. -/
theorem Theorem_6_3_a : FANIND.REFL :=
  FANIND.unitProof_FANIND.2

/-- Theorem 6.3, part 2 of 3. -/
theorem Theorem_6_3_b : JOIN68.VIII_6_3 :=
  JOIN68.unitProof_JOIN68.2.2.2.2.2.2.2.2.1

/-- Theorem 6.3, part 3 of 3. -/
theorem Theorem_6_3_c : FANEQK.UNIT_FANEQK :=
  FANEQK.unitProof_FANEQK

/-- Corollary 6.4, part 1 of 2. -/
theorem Corollary_6_4_a : FANWEDGE.UNIT_FANWEDGE :=
  FANWEDGE.unitProof_FANWEDGE

/-- Corollary 6.4, part 2 of 2. -/
theorem Corollary_6_4_b : FANREST.SPHERES :=
  FANREST.unitProof_FANREST.2.2

/-- Example 6.5. -/
theorem Example_6_5 : FANJOIN.EX65 :=
  FANJOIN.unitProof_FANJOIN.2.2.2

/-- Lemma 6.6, part 1 of 3. -/
theorem Lemma_6_6_a : REFLX.L66 :=
  REFLX.unitProof_REFLX.2.1

/-- Lemma 6.6, part 2 of 3. -/
theorem Lemma_6_6_b : FCJOINE.BALANCED :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Lemma 6.6, part 3 of 3. -/
theorem Lemma_6_6_c : ROTHTY.UNIT_ROTHTY :=
  ROTHTY.unitProof_ROTHTY

/-- Lemma 6.7. -/
theorem Lemma_6_7 : REFLX.L67 :=
  REFLX.unitProof_REFLX.2.2.2.1

/-- Theorem 6.8 (normalising isometries). -/
theorem Theorem_6_8 : FANGAPA.T68 :=
  FANGAPA.unitProof_FANGAPA.2.1

/-- Lemma 6.9. -/
theorem Lemma_6_9 : REFLX.L69 :=
  REFLX.unitProof_REFLX.2.2.2.2.2.1

/-- Corollary 6.10, part 1 of 3. -/
theorem Corollary_6_10_a : REFLX.MAIN2 :=
  REFLX.unitProof_REFLX.1

/-- Corollary 6.10, part 2 of 3. -/
theorem Corollary_6_10_b : FANJOIN.THMC :=
  FANJOIN.unitProof_FANJOIN.2.1

/-- Corollary 6.10, part 3 of 3. -/
theorem Corollary_6_10_c : FANDIH.UNIT_FANDIH :=
  FANDIH.unitProof_FANDIH

/-- Example 6.11 (a flat), part 1 of 5. -/
theorem Example_6_11_a : REFLX.EX611 :=
  REFLX.unitProof_REFLX.2.2.2.2.2.2

/-- Example 6.11 (a flat), part 2 of 5. -/
theorem Example_6_11_b : FANGAPA.EXFAN :=
  FANGAPA.unitProof_FANGAPA.2.2.2.2.2.2.2.2.2.2.1

/-- Example 6.11 (a flat), part 3 of 5. -/
theorem Example_6_11_c : FANGAPA.EXCONJ :=
  FANGAPA.unitProof_FANGAPA.2.2.2.2.2.2.2.2.2.2.2

/-- Example 6.11 (a flat), part 4 of 5. -/
theorem Example_6_11_d : SXFLAT.UNIT_SXFLAT :=
  SXFLAT.unitProof_SXFLAT

/-- Example 6.11 (a flat), part 5 of 5. -/
theorem Example_6_11_e : FANGAPA.MODEL :=
  FANGAPA.unitProof_FANGAPA.2.2.2.2.2.2.2.2.2.1

/-- Lemma 6.12, part 1 of 2. -/
theorem Lemma_6_12_a : PLSPH.SPHERE :=
  PLSPH.unitProof_PLSPH.2.2.2.2.2

/-- Lemma 6.12, part 2 of 2. -/
theorem Lemma_6_12_b : PLSPHW.FIXED :=
  PLSPHW.unitProof_PLSPHW.1

/-- Corollary 6.13, part 1 of 5. -/
theorem Corollary_6_13_a : PLSPHW.DOUBLED :=
  PLSPHW.unitProof_PLSPHW.2.2.1

/-- Corollary 6.13, part 2 of 5. -/
theorem Corollary_6_13_b : PLSPHW.TRACEPL :=
  PLSPHW.unitProof_PLSPHW.2.2.2.2.1

/-- Corollary 6.13, part 3 of 5. -/
theorem Corollary_6_13_c : PLSPHW.Q85PL :=
  PLSPHW.unitProof_PLSPHW.2.2.2.2.2

/-- Corollary 6.13, part 4 of 5. -/
theorem Corollary_6_13_d : PLSPHW.PRODUCT :=
  PLSPHW.unitProof_PLSPHW.2.1

/-- Corollary 6.13, part 5 of 5. -/
theorem Corollary_6_13_e : PLSPHW.ALLW :=
  PLSPHW.unitProof_PLSPHW.2.2.2.1

/-- Theorem 7.1, part 1 of 2. -/
theorem Theorem_7_1_a : ROTHTY.ROWS :=
  ROTHTY.unitProof_ROTHTY.2.1

/-- Theorem 7.1, part 2 of 2. -/
theorem Theorem_7_1_b : FANGAPB.THM71 :=
  FANGAPB.unitProof_FANGAPB.2.2.2.1

/-- Corollary 7.2, part 1 of 2. -/
theorem Corollary_7_2_a : FANDIH.UNIT_FANDIH :=
  FANDIH.unitProof_FANDIH

/-- Corollary 7.2, part 2 of 2. -/
theorem Corollary_7_2_b : FANELEM.ORBIT :=
  FANELEM.unitProof_FANELEM.2.2.2.2.2

/-- Theorem 7.3, part 1 of 2. Here: the clause `L73` of this theorem. -/
theorem Theorem_7_3_a : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Theorem 7.3, part 2 of 2. -/
theorem Theorem_7_3_b : FANPERM.UNIT_FANPERM :=
  FANPERM.unitProof_FANPERM

/-- Lemma 7.4. -/
theorem Lemma_7_4 : FANGAPB.THMD :=
  FANGAPB.unitProof_FANGAPB.2.2.1

/-- Lemma 7.5, part 1 of 2. -/
theorem Lemma_7_5_a : P6L25.UNIT_P6L25 :=
  P6L25.unitProof_P6L25

/-- Lemma 7.5, part 2 of 2. -/
theorem Lemma_7_5_b : P6L25.GeneralTrace :=
  P6L25.unitProof_P6L25.1

/-- Theorem 7.6 (traces of the rotations), part 1 of 2. -/
theorem Theorem_7_6_a : VI1STEP.ROTATIONS :=
  VI1STEP.unitProof_VI1STEP.2.2.1

/-- Theorem 7.6 (traces of the rotations), part 2 of 2. -/
theorem Theorem_7_6_b : type_of% C86.unit_CONJ86FULL :=
  C86.unit_CONJ86FULL

/-- Theorem 7.7. -/
theorem Theorem_7_7 : FANGAPA.T77 :=
  FANGAPA.unitProof_FANGAPA.2.2.1

/-- Corollary 7.8, part 1 of 2. -/
theorem Corollary_7_8_a : FANGAPB.COR78 :=
  FANGAPB.unitProof_FANGAPB.2.2.2.2.1

/-- Corollary 7.8, part 2 of 2. -/
theorem Corollary_7_8_b : FCJOINB.LINKWEDGE :=
  FCJOINB.unitProof_FCJOINB.1

/-- Lemma 7.9. -/
theorem Lemma_7_9 : E4AB.UNIT_E4AB :=
  E4AB.unitProof_E4AB

/-- Lemma 7.10. Here: the clause `SPLITS` of this theorem. -/
theorem Lemma_7_10 : ROTLINKS.UNIT_ROTLINKS :=
  ROTLINKS.unitProof_ROTLINKS

/-- Theorem 7.11. -/
theorem Theorem_7_11 : FANGAPB.THM711 :=
  FANGAPB.unitProof_FANGAPB.2.2.2.2.2.1

/-- Example 7.12. -/
theorem Example_7_12 : FANGAPBX.EX712 :=
  FANGAPBX.unitProof_FANGAPBX.1

/-- Proposition 7.13, part 1 of 6. -/
theorem Proposition_7_13_a : FCJOIND.LINKROT :=
  FCJOIND.unitProof_FCJOIND.1

/-- Proposition 7.13, part 2 of 6. -/
theorem Proposition_7_13_b : FCJOINB.LINKCPF :=
  FCJOINB.unitProof_FCJOINB.2.1

/-- Proposition 7.13, part 3 of 6. -/
theorem Proposition_7_13_c : LINKG.UNIT_LINKG :=
  LINKG.unitProof_LINKG

/-- Proposition 7.13, part 4 of 6. -/
theorem Proposition_7_13_d : LINKC.UNIT_LINKD :=
  LINKC.unitProof_LINKD

/-- Proposition 7.13, part 5 of 6. -/
theorem Proposition_7_13_e : FANGAPB.UNIT_FANGAPB :=
  FANGAPB.unitProof_FANGAPB

/-- Proposition 7.13, part 6 of 6. -/
theorem Proposition_7_13_f : FANZETA.UNIT_FANZETA :=
  FANZETA.unitProof_FANZETA

/-- Theorem 7.14, part 1 of 2. -/
theorem Theorem_7_14_a : TWROT.EXTROWS :=
  TWROT.unitProof_TWROT.2.1

/-- Theorem 7.14, part 2 of 2. -/
theorem Theorem_7_14_b : TWROT.EXTTRACE :=
  TWROT.unitProof_TWROT.2.2.1

/-- Lemma 7.15. -/
theorem Lemma_7_15 : TWROT.EXTPARK :=
  TWROT.unitProof_TWROT.2.2.2

/-- Theorem 7.16, part 1 of 7. -/
theorem Theorem_7_16_a : FCJOINE.ALLLINKS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Theorem 7.16, part 2 of 7. -/
theorem Theorem_7_16_b : type_of% linkform :=
  linkform

/-- Theorem 7.16, part 3 of 7. -/
theorem Theorem_7_16_c : type_of% onecomp :=
  onecomp

/-- Theorem 7.16, part 4 of 7. -/
theorem Theorem_7_16_d : type_of% nonrealtwists :=
  nonrealtwists

/-- Theorem 7.16, part 5 of 7. -/
theorem Theorem_7_16_e : type_of% twists :=
  twists

/-- Theorem 7.16, part 6 of 7. -/
theorem Theorem_7_16_f : ROTLINKS.UNIT_ROTLINKS :=
  ROTLINKS.unitProof_ROTLINKS

/-- Theorem 7.16, part 7 of 7. -/
theorem Theorem_7_16_g : FANGAPB.UNIT_FANGAPB :=
  FANGAPB.unitProof_FANGAPB

/-- Example 8.1 (rank one), part 1 of 3. -/
theorem Example_8_1_a : FANEX.RANK1 :=
  FANEX.unitProof_FANEX.2.2

/-- Example 8.1 (rank one), part 2 of 3. -/
theorem Example_8_1_b : FANEXB.TYPEA1 :=
  FANEXB.unitProof_FANEXB.2.1

/-- Example 8.1 (rank one), part 3 of 3. -/
theorem Example_8_1_c : FANDET.UNIT_FANDET :=
  FANDET.unitProof_FANDET

/-- Example 8.2 (rank two), part 1 of 3. -/
theorem Example_8_2_a : FANEX.RANK2 :=
  FANEX.unitProof_FANEX.1

/-- Example 8.2 (rank two), part 2 of 3. -/
theorem Example_8_2_b : L90SPH.UPSTAIRS :=
  L90SPH.unitProof_L90SPH.2.2

/-- Example 8.2 (rank two), part 3 of 3. -/
theorem Example_8_2_c : FANEX.TYPEA2 :=
  FANEX.unitProof_FANEX.2.1

/-- Example 8.3 (type $A_2$). -/
theorem Example_8_3 : FANEXB.TYPEA2B :=
  FANEXB.unitProof_FANEXB.2.2

/-- Proposition 8.4. -/
theorem Proposition_8_4 : FANCOR.TYPES :=
  FANCOR.unitProof_FANCOR.2.1

/-- Question 8.5, part 1 of 6. -/
theorem Question_8_5_a : REM8.OCTAGON :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.5, part 2 of 6. Here: the clause `L92` of this theorem. -/
theorem Question_8_5_b : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Question 8.5, part 3 of 6. -/
theorem Question_8_5_c : FANATYPEA.UNIT_FANATYPEA :=
  FANATYPEA.unitProof_FANATYPEA

/-- Question 8.5, part 4 of 6. -/
theorem Question_8_5_d : FANB3H.TYPEB3 :=
  FANB3H.unitProof_FANB3H.1

/-- Question 8.5, part 5 of 6. -/
theorem Question_8_5_e : FANTIGHT.UNIT_FANTIGHT :=
  FANTIGHT.unitProof_FANTIGHT

/-- Question 8.5, part 6 of 6. -/
theorem Question_8_5_f : FANB3H.ONLY :=
  FANB3H.unitProof_FANB3H.2.2.2.1

/-- Theorem 8.6. -/
theorem Theorem_8_6 : FANLINKD.LINK :=
  FANLINKD.unitProof_FANLINKD.2.1

/-- Corollary 8.7. -/
theorem Corollary_8_7 : FANLINKD.POLY :=
  FANLINKD.unitProof_FANLINKD.2.2

/-- Question 8.8, part 1 of 14. -/
theorem Question_8_8_a : FCJOINE.REALSH :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 2 of 14. -/
theorem Question_8_8_b : REM8.REALROOT :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 3 of 14. -/
theorem Question_8_8_c : REM8.FACES :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 4 of 14. -/
theorem Question_8_8_d : REM8.FLATW :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 5 of 14. -/
theorem Question_8_8_e : REM8.HALFTURN :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 6 of 14. -/
theorem Question_8_8_f : FCJOINE.SMALLS :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 7 of 14. -/
theorem Question_8_8_g : REM1.GRAPHCM :=
  REM1.unitProof_REM1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.8, part 8 of 14. -/
theorem Question_8_8_h : UniA.CMTWO :=
  UniA.unitProof_ROWDIM4.1

/-- Question 8.8, part 9 of 14. -/
theorem Question_8_8_i : JOIN3B.T913 :=
  JOIN3B.unitProof_JOIN3B.2.2.2.1

/-- Question 8.8, part 10 of 14. -/
theorem Question_8_8_j : L85REAL.COR913A :=
  L85REAL.unitProof_L85REAL.1

/-- Question 8.8, part 11 of 14. -/
theorem Question_8_8_k : L85REAL.COR913B :=
  L85REAL.unitProof_L85REAL.2.1

/-- Question 8.8, part 12 of 14. -/
theorem Question_8_8_l : L85REAL.COR913C :=
  L85REAL.unitProof_L85REAL.2.2.1

/-- Question 8.8, part 13 of 14. -/
theorem Question_8_8_m : P3HT.UNIT_P3P86 :=
  P3HT.unitProof_P3P86

/-- Question 8.8, part 14 of 14. -/
theorem Question_8_8_n : FANGAPB.UNIT_FANGAPB :=
  FANGAPB.unitProof_FANGAPB

/-- Question 8.9, part 1 of 4. -/
theorem Question_8_9_a : FANCHAR.UNIT_FANCHAR :=
  FANCHAR.unitProof_FANCHAR

/-- Question 8.9, part 2 of 4. -/
theorem Question_8_9_b : REM8.WINLIFT :=
  REM8.unitProof_REM8.2.1

/-- Question 8.9, part 3 of 4. -/
theorem Question_8_9_c : REM8.TYPEA3 :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Question 8.9, part 4 of 4. -/
theorem Question_8_9_d : FTCOX.UNIT_FTCOX :=
  FTCOX.unitProof_FTCOX

/-- Example 8.10 (type $A_3$), part 1 of 35. -/
theorem Example_8_10_a : EXA3.VECTORS :=
  EXA3.unitProof_EXA3.2.1

/-- Example 8.10 (type $A_3$), part 2 of 35. -/
theorem Example_8_10_b : FANGAPBX.ORBITS :=
  FANGAPBX.unitProof_FANGAPBX.2.1

/-- Example 8.10 (type $A_3$), part 3 of 35. -/
theorem Example_8_10_c : EXA3.MODEL :=
  EXA3.unitProof_EXA3.2.2.1

/-- Example 8.10 (type $A_3$), part 4 of 35. -/
theorem Example_8_10_d : EXA3.CLUSTERS :=
  EXA3.unitProof_EXA3.2.2.2.1

/-- Example 8.10 (type $A_3$), part 5 of 35. -/
theorem Example_8_10_e : FANGAPBX.DIAGONALS :=
  FANGAPBX.unitProof_FANGAPBX.2.2.1

/-- Example 8.10 (type $A_3$), part 6 of 35. -/
theorem Example_8_10_f : EXA3ORB.REFL1 :=
  EXA3ORB.unitProof_EXA3ORB.2.1

/-- Example 8.10 (type $A_3$), part 7 of 35. -/
theorem Example_8_10_g : EXA3ORB.REFL2 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.1

/-- Example 8.10 (type $A_3$), part 8 of 35. -/
theorem Example_8_10_h : FCJOINE.LABTWF :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 9 of 35. -/
theorem Example_8_10_i : REM8.FANTEXT :=
  REM8.unitProof_REM8.2.2.1

/-- Example 8.10 (type $A_3$), part 10 of 35. -/
theorem Example_8_10_j : VIII10B.UNIT_VIII10B :=
  VIII10B.unitProof_VIII10B

/-- Example 8.10 (type $A_3$), part 11 of 35. -/
theorem Example_8_10_k : EXA3ORB.LABELLINGS :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 12 of 35. -/
theorem Example_8_10_l : EXA3.FACENUMBERS :=
  EXA3.unitProof_EXA3.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 13 of 35. -/
theorem Example_8_10_m : EXA3.CLASSES :=
  EXA3.unitProof_EXA3.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 14 of 35. Here: the clause `EDGES` of this theorem. -/
theorem Example_8_10_n : EXA3.UNIT_EXA3 :=
  EXA3.unitProof_EXA3

/-- Example 8.10 (type $A_3$), part 15 of 35. -/
theorem Example_8_10_o : FCJOINE.TABLEFT :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 16 of 35. Here: the clause `SphereNumbersEq` of this theorem. -/
theorem Example_8_10_p : L80S.UNIT_L80SGN :=
  L80S.unitProof_L80SGN

/-- Example 8.10 (type $A_3$), part 17 of 35. -/
theorem Example_8_10_q : FANJOIN.EX65 :=
  FANJOIN.unitProof_FANJOIN.2.2.2

/-- Example 8.10 (type $A_3$), part 18 of 35. -/
theorem Example_8_10_r : EXA3.CUBE :=
  EXA3.unitProof_EXA3.2.2.2.2.2.2.2

/-- Example 8.10 (type $A_3$), part 19 of 35. -/
theorem Example_8_10_s : FANGAPB.NEGJ :=
  FANGAPB.unitProof_FANGAPB.2.2.2.2.2.2.2.2

/-- Example 8.10 (type $A_3$), part 20 of 35. -/
theorem Example_8_10_t : EXA3ORB.ROT1 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.1

/-- Example 8.10 (type $A_3$), part 21 of 35. -/
theorem Example_8_10_u : EXA3ORB.SWAP12 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 22 of 35. -/
theorem Example_8_10_v : EXA3ORB.ROT2 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 23 of 35. -/
theorem Example_8_10_w : EXA3ORB.CYCLE3 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.2.2.2.2.2.2

/-- Example 8.10 (type $A_3$), part 24 of 35. -/
theorem Example_8_10_x : EXA3ORB.ROT3 :=
  EXA3ORB.unitProof_EXA3ORB.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 25 of 35. -/
theorem Example_8_10_y : EXA3.DIMENSIONS :=
  EXA3.unitProof_EXA3.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 26 of 35. -/
theorem Example_8_10_z : FCJOINE.TABRIGHT :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 27 of 35. -/
theorem Example_8_10_za : FANGAPB.MAIN1 :=
  FANGAPB.unitProof_FANGAPB.2.1

/-- Example 8.10 (type $A_3$), part 28 of 35. -/
theorem Example_8_10_zb : EXA3ORB.UNIT_EXA3ORB :=
  EXA3ORB.unitProof_EXA3ORB

/-- Example 8.10 (type $A_3$), part 29 of 35. -/
theorem Example_8_10_zc : FANGAPB.CONJ :=
  FANGAPB.unitProof_FANGAPB.2.2.2.2.2.2.2.1

/-- Example 8.10 (type $A_3$), part 30 of 35. -/
theorem Example_8_10_zd : FANJOIN.THMC :=
  FANJOIN.unitProof_FANJOIN.2.1

/-- Example 8.10 (type $A_3$), part 32 of 35. -/
theorem Example_8_10_zf : type_of% @P4TR.polygon_even_mid :=
  @P4TR.polygon_even_mid

/-- Example 8.10 (type $A_3$), part 34 of 35. -/
theorem Example_8_10_zh : FUSSRAY.UNIT_FUSSRAY :=
  FUSSRAY.unitProof_FUSSRAY

/-- Example 8.10 (type $A_3$), part 35 of 35. -/
theorem Example_8_10_zi : REM1.UNIT_REM1 :=
  REM1.unitProof_REM1

/-- Lemma 9.1. -/
theorem Lemma_9_1 : type_of% VIII91.unitProof_VIII91 :=
  VIII91.unitProof_VIII91

/-- Proposition 9.2, part 1 of 2. Here: the clause `L92` of this theorem. -/
theorem Proposition_9_2_a : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Proposition 9.2, part 2 of 2. -/
theorem Proposition_9_2_b : FTDIH.UNIT_FTDIH :=
  FTDIH.unitProof_FTDIH

/-- Proposition 9.3, part 1 of 2. -/
theorem Proposition_9_3_a : FANCOR.TYPES :=
  FANCOR.unitProof_FANCOR.2.1

/-- Proposition 9.3, part 2 of 2. -/
theorem Proposition_9_3_b : VIII93U.UNIT_VIII93U :=
  VIII93U.unitProof_VIII93U

/-- Theorem 9.4, part 1 of 3. -/
theorem Theorem_9_4_a : JOIN68.VIII_9_4 :=
  JOIN68.unitProof_JOIN68.2.2.2.2.2.2.2.2.2.1

/-- Corollary 9.5, part 1 of 2. -/
theorem Corollary_9_5_a : FCJOINE.RANKTWO :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Corollary 9.5, part 2 of 2. -/
theorem Corollary_9_5_b : FUSSI2.CORI2 :=
  FUSSI2.unitProof_FUSSI2.2

/-- Theorem 9.6, part 1 of 2. Here: the clause `L96` of this theorem; the clause `FanAll` of this theorem. -/
theorem Theorem_9_6_a : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Theorem 9.6, part 2 of 2. -/
theorem Theorem_9_6_b : FTCOX.UNIT_FTCOX :=
  FTCOX.unitProof_FTCOX

/-- Theorem 9.7, part 1 of 2. -/
theorem Theorem_9_7_a : FANRAD.UNIT_FANRAD :=
  FANRAD.unitProof_FANRAD

/-- Theorem 9.7, part 2 of 2. -/
theorem Theorem_9_7_b : FANCOR.CRITERION :=
  FANCOR.unitProof_FANCOR.1

/-- Lemma 9.8. -/
theorem Lemma_9_8 : SEC9X.L98 :=
  SEC9X.unitProof_SEC9X.1

/-- Lemma 9.9. -/
theorem Lemma_9_9 : SEC9X.L99 :=
  SEC9X.unitProof_SEC9X.2.2.1

/-- Lemma 9.10. -/
theorem Lemma_9_10 : SEC9X.L910 :=
  SEC9X.unitProof_SEC9X.2.2.2.1

/-- Lemma 9.11. -/
theorem Lemma_9_11 : SEC9X.L911 :=
  SEC9X.unitProof_SEC9X.2.2.2.2.1

/-- Theorem 9.12, part 1 of 2. -/
theorem Theorem_9_12_a : MOORDERS.UNIT_MOORDERS :=
  MOORDERS.unitProof_MOORDERS

/-- Theorem 9.12, part 2 of 2. Here: the clause `StE` of this theorem. -/
theorem Theorem_9_12_b : MOALLPAIRS.UNIT_MOALLPAIRS :=
  MOALLPAIRS.unitProof_MOALLPAIRS

/-- Lemma 9.13. -/
theorem Lemma_9_13 : MOORDERS.UNIT_MOORDERS :=
  MOORDERS.unitProof_MOORDERS

/-- Corollary 9.14. -/
theorem Corollary_9_14 : SEC9X.C914 :=
  SEC9X.unitProof_SEC9X.2.2.2.2.2.1

/-- Lemma 9.15. -/
theorem Lemma_9_15 : SEC9X.L915 :=
  SEC9X.unitProof_SEC9X.2.2.2.2.2.2.2.1

/-- Lemma 9.16. -/
theorem Lemma_9_16 : SEC9X.L916 :=
  SEC9X.unitProof_SEC9X.2.2.2.2.2.2.2.2

/-- Theorem 9.17 (convex polytopes), part 1 of 6. -/
theorem Theorem_9_17_a : FANRAD.UNIT_FANRAD :=
  FANRAD.unitProof_FANRAD

/-- Theorem 9.17 (convex polytopes), part 2 of 6. -/
theorem Theorem_9_17_b : FANTHM3.UNIT_FANTHM3 :=
  FANTHM3.unitProof_FANTHM3

/-- Theorem 9.17 (convex polytopes), part 3 of 6. -/
theorem Theorem_9_17_c : FANATYPEA.UNIT_FANATYPEA :=
  FANATYPEA.unitProof_FANATYPEA

/-- Theorem 9.17 (convex polytopes), part 4 of 6. -/
theorem Theorem_9_17_d : FANB3H.QPOLYTOPE :=
  FANB3H.unitProof_FANB3H.2.2.2.2

/-- Theorem 9.17 (convex polytopes), part 5 of 6. -/
theorem Theorem_9_17_e : FANTIGHT.UNIT_FANTIGHT :=
  FANTIGHT.unitProof_FANTIGHT

/-- Theorem 9.17 (convex polytopes), part 6 of 6. -/
theorem Theorem_9_17_f : FANTHM2.UNIT_FANTHM2 :=
  FANTHM2.unitProof_FANTHM2

/-- Theorem 9.18 (three types, checked case by case), part 1 of 4. -/
theorem Theorem_9_18_a : FANATYPEA.UNIT_FANATYPEA :=
  FANATYPEA.unitProof_FANATYPEA

/-- Theorem 9.18 (three types, checked case by case), part 2 of 4. -/
theorem Theorem_9_18_b : FANTIGHT.UNIT_FANTIGHT :=
  FANTIGHT.unitProof_FANTIGHT

/-- Theorem 9.18 (three types, checked case by case), part 3 of 4. -/
theorem Theorem_9_18_c : FANB3H.TYPEB3 :=
  FANB3H.unitProof_FANB3H.1

/-- Theorem 9.18 (three types, checked case by case), part 4 of 4. -/
theorem Theorem_9_18_d : FANB3H.DIAGRAMB3 :=
  FANB3H.unitProof_FANB3H.2.1

/-- Proposition 9.19. -/
theorem Proposition_9_19 : FANTIGHT.UNIT_FANTIGHT :=
  FANTIGHT.unitProof_FANTIGHT

/-- Proposition 9.20, part 1 of 2. -/
theorem Proposition_9_20_a : FANSTART.UNIT_FANSTART :=
  FANSTART.unitProof_FANSTART

/-- Proposition 9.20, part 2 of 2. -/
theorem Proposition_9_20_b : FANEND.ANSWER :=
  FANEND.unitProof_FANEND.2.2.2.2.1

/-- Theorem 9.21. -/
theorem Theorem_9_21 : SYMPOLY.UNIT_SYMPOLY :=
  SYMPOLY.unitProof_SYMPOLY

/-- Lemma 10.1, part 1 of 4. -/
theorem Lemma_10_1_a : FCJOINE.EXCHP :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.1

/-- Lemma 10.1, part 2 of 4. Here: the clause `IsEx` of this theorem. -/
theorem Lemma_10_1_b : VIII10A.UNIT_VIII10A :=
  VIII10A.unitProof_VIII10A

/-- Lemma 10.1, part 3 of 4. -/
theorem Lemma_10_1_c : VIII10B.UNIT_VIII10B :=
  VIII10B.unitProof_VIII10B

/-- Lemma 10.1, part 4 of 4. Here: the clause `S_exmat` of this theorem. -/
theorem Lemma_10_1_d : FLISO6.UNIT_FLISO6 :=
  FLISO6.unitProof_FLISO6

/-- Proposition 10.2. -/
theorem Proposition_10_2 : VIII10A.UNIT_VIII10A :=
  VIII10A.unitProof_VIII10A

/-- Lemma 10.3. -/
theorem Lemma_10_3 : VIII10B.UNIT_VIII10B :=
  VIII10B.unitProof_VIII10B

/-- Lemma 10.4, part 1 of 3. -/
theorem Lemma_10_4_a : VIII10B.UNIT_VIII10B :=
  VIII10B.unitProof_VIII10B

/-- Lemma 10.4, part 2 of 3. Here: the clause `S_atlas` of this theorem. -/
theorem Lemma_10_4_b : FLISO6.UNIT_FLISO6 :=
  FLISO6.unitProof_FLISO6

/-- Lemma 10.4, part 3 of 3. Here: the clause `S_BR` of this theorem. -/
theorem Lemma_10_4_c : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Theorem 10.5 (stability space). -/
theorem Theorem_10_5 : JOIN68.VIII_10_5 :=
  JOIN68.unitProof_JOIN68.2.2.2.2.2.2.2.2.2.2.1

/-- Lemma 10.6. Here: the clause `Mir1` of this theorem; the clause `Mir2` of this theorem. -/
theorem Lemma_10_6 : VIII10C.UNIT_VIII10C :=
  VIII10C.unitProof_VIII10C

/-- Proposition 10.7. Here: the clause `L107` of this theorem. -/
theorem Proposition_10_7 : VIII1STEP.UNIT_VIII1STEP :=
  VIII1STEP.unitProof_VIII1STEP

/-- Lemma 10.8, part 1 of 2. Here: the clause `S_charts` of this theorem. -/
theorem Lemma_10_8_a : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Lemma 10.8, part 2 of 2. -/
theorem Lemma_10_8_b : CLHALF.UNIT_CLHALF :=
  CLHALF.unitProof_CLHALF

/-- Theorem 10.9 (complex structure), part 1 of 5. -/
theorem Theorem_10_9_a : HOLALL.UNIT_HOLALL :=
  HOLALL.unitProof_HOLALL

/-- Theorem 10.9 (complex structure), part 2 of 5. Here: the clause `S_hol` of this theorem. -/
theorem Theorem_10_9_b : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Theorem 10.9 (complex structure), part 3 of 5. -/
theorem Theorem_10_9_c : CLMFD.UNIT_CLMFD :=
  CLMFD.unitProof_CLMFD

/-- Theorem 10.9 (complex structure), part 4 of 5. -/
theorem Theorem_10_9_d : CLSOL.UNIT_CLSOL :=
  CLSOL.unitProof_CLSOL

/-- Theorem 10.9 (complex structure), part 5 of 5. -/
theorem Theorem_10_9_e : BRCHART.UNIT_BRCHART :=
  BRCHART.unitProof_BRCHART

/-- Proposition 10.10, part 1 of 2. Here: the clause `S_BR` of this theorem. -/
theorem Proposition_10_10_a : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Proposition 10.10, part 2 of 2. -/
theorem Proposition_10_10_b : BRCHART.UNIT_BRCHART :=
  BRCHART.unitProof_BRCHART

/-- Corollary 10.11, part 1 of 3. -/
theorem Corollary_10_11_a : BRCHART.UNIT_STAB :=
  BRCHART.unitProof_STAB

/-- Corollary 10.11, part 2 of 3. -/
theorem Corollary_10_11_b : BRCHART.UNIT_ADE :=
  BRCHART.unitProof_ADE

/-- Corollary 10.11, part 3 of 3. -/
theorem Corollary_10_11_c : BRCHART.UNIT_ADE_SIGN :=
  BRCHART.unitProof_ADE_SIGN

/-- Remark 10.12, part 1 of 5. Here: the clause `S_supp` of this theorem; the clause `S_inverse` of this theorem. -/
theorem Remark_10_12_a : FLISO6.UNIT_FLISO6 :=
  FLISO6.unitProof_FLISO6

/-- Remark 10.12, part 2 of 5. -/
theorem Remark_10_12_b : BRCHART.UNIT_STAB :=
  BRCHART.unitProof_STAB

/-- Remark 10.12, part 3 of 5. -/
theorem Remark_10_12_c : BRCHART.UNIT_COR :=
  BRCHART.unitProof_COR

/-- Remark 10.12, part 4 of 5. Here: the clause `S_BR` of this theorem; the clause `S_BRstep` of this theorem; the clause `S_charts` of this theorem; the clause `S_dict` of this theorem. -/
theorem Remark_10_12_d : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Remark 10.12, part 5 of 5. -/
theorem Remark_10_12_e : BRCHART.UNIT_BRCHART :=
  BRCHART.unitProof_BRCHART

/-- Theorem 11.1 (Fuss fan). Here: the clause `T111` of this theorem. -/
theorem Theorem_11_1 : VIII11J.UNIT_VIII11J :=
  VIII11J.unitProof_VIII11J

/-- Corollary 11.2, part 1 of 7. Here: the clause `C112` of this theorem. -/
theorem Corollary_11_2_a : VIII11J.UNIT_VIII11J :=
  VIII11J.unitProof_VIII11J

/-- Corollary 11.2, part 2 of 7. -/
theorem Corollary_11_2_b : FCJOINC.ROTFUSS :=
  FCJOINC.unitProof_FCJOINC.1

/-- Corollary 11.2, part 3 of 7. -/
theorem Corollary_11_2_c : FCJOINC.DUALFUSS :=
  FCJOINC.unitProof_FCJOINC.2.1

/-- Corollary 11.2, part 4 of 7. -/
theorem Corollary_11_2_d : FLEVM.COR3 :=
  FLEVM.unitProof_FLEVM.2.1

/-- Corollary 11.2, part 5 of 7. -/
theorem Corollary_11_2_e : FUSSFAN.REFL :=
  FUSSFAN.unitProof_FUSSFAN.2.2.1

/-- Corollary 11.2, part 6 of 7. -/
theorem Corollary_11_2_f : ROTHTY.UNIT_ROTHTY :=
  ROTHTY.unitProof_ROTHTY

/-- Corollary 11.2, part 7 of 7. -/
theorem Corollary_11_2_g : A3EASY.UNIT_A3EASY :=
  A3EASY.unitProof_A3EASY

/-- Lemma 11.3. Here: the clause `S113` of this theorem. -/
theorem Lemma_11_3 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.4. Here: the clause `S114` of this theorem. -/
theorem Lemma_11_4 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Definition 11.5, part 1 of 3. Here: the clause `LkV` of this theorem. -/
theorem Definition_11_5_a : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Definition 11.5, part 2 of 3. Here: the clause `Lkd` of this theorem. -/
theorem Definition_11_5_b : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Definition 11.5, part 3 of 3. Here: the clause `MATCH` of this theorem. -/
theorem Definition_11_5_c : VIII11J.UNIT_VIII11J :=
  VIII11J.unitProof_VIII11J

/-- Lemma 11.6. Here: the clause `S116` of this theorem. -/
theorem Lemma_11_6 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.7. Here: the clause `S117` of this theorem. -/
theorem Lemma_11_7 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Proposition 11.8. Here: the clause `S118` of this theorem. -/
theorem Proposition_11_8 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.9. Here: the clause `PIECES` of this theorem. -/
theorem Lemma_11_9 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Definition 11.10. Here: the clause `Xm` of this theorem; the clause `Km` of this theorem. -/
theorem Definition_11_10 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Lemma 11.11. Here: the clause `MX` of this theorem. -/
theorem Lemma_11_11 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Proposition 11.12. Here: the clause `MCONES` of this theorem. -/
theorem Proposition_11_12 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Lemma 11.13. Here: the clause `MSPAN` of this theorem. -/
theorem Lemma_11_13 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Lemma 11.14. Here: the clause `MMONO` of this theorem. -/
theorem Lemma_11_14 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Proposition 11.15. Here: the clause `MCONTRACT` of this theorem. -/
theorem Proposition_11_15 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Theorem 11.16 (Fuss sign law). Here: the clause `S1116` of this theorem. -/
theorem Theorem_11_16 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Corollary 11.17. Here: the clause `S1117` of this theorem. -/
theorem Corollary_11_17 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Definition 11.18. Here: the clause `S1118` of this theorem. -/
theorem Definition_11_18 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.19. Here: the clause `S1119` of this theorem. -/
theorem Lemma_11_19 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.20. Here: the clause `MNEXT` of this theorem. -/
theorem Lemma_11_20 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Lemma 11.21. Here: the clause `S1121` of this theorem. -/
theorem Lemma_11_21 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Proposition 11.22. Here: the clause `MWALLS` of this theorem. -/
theorem Proposition_11_22 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Proposition 11.23. Here: the clause `S1123` of this theorem. -/
theorem Proposition_11_23 : VIII11M.UNIT_VIII11M :=
  VIII11M.unitProof_VIII11M

/-- Lemma 11.24. Here: the clause `MORTH` of this theorem. -/
theorem Lemma_11_24 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Lemma 11.25. Here: the clause `MSTAR` of this theorem. -/
theorem Lemma_11_25 : VIII11C.UNIT_VIII11C :=
  VIII11C.unitProof_VIII11C

/-- Theorem 11.26 (homology and traces), part 1 of 4. -/
theorem Theorem_11_26_a : FCJOINE.FUSSHOM :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Theorem 11.26 (homology and traces), part 2 of 4. -/
theorem Theorem_11_26_b : ROTLEV.SETS :=
  ROTLEV.unitProof_ROTLEV.1

/-- Theorem 11.26 (homology and traces), part 3 of 4. -/
theorem Theorem_11_26_c : FUSSLEM.MAPS :=
  FUSSLEM.unitProof_FUSSLEM.1

/-- Theorem 11.26 (homology and traces), part 4 of 4. -/
theorem Theorem_11_26_d : ROTHTY.UNIT_ROTHTY :=
  ROTHTY.unitProof_ROTHTY

/-- Corollary 11.27, part 1 of 4. -/
theorem Corollary_11_27_a : FCJOINE.FUSSTWO :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Corollary 11.27, part 2 of 4. -/
theorem Corollary_11_27_b : ROTLEV.WHOLE :=
  ROTLEV.unitProof_ROTLEV.2.2.1

/-- Corollary 11.27, part 3 of 4. -/
theorem Corollary_11_27_c : ROTLEV.ONEMAP :=
  ROTLEV.unitProof_ROTLEV.2.1

/-- Corollary 11.27, part 4 of 4. -/
theorem Corollary_11_27_d : FUSSLEM.UNIT_FUSSLEM :=
  FUSSLEM.unitProof_FUSSLEM

/-- Example 11.28, part 2 of 3. -/
theorem Example_11_28_b : REM8.DIHM :=
  REM8.unitProof_REM8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Example 11.28, part 3 of 3. -/
theorem Example_11_28_c : FANGAPBX.RANK1 :=
  FANGAPBX.unitProof_FANGAPBX.2.2.2

/-- Lemma 11.29. -/
theorem Lemma_11_29 : FUSSLEM.L1129 :=
  FUSSLEM.unitProof_FUSSLEM.2.1

/-- Proposition 11.30, part 1 of 3. -/
theorem Proposition_11_30_a : FCJOINE.FUSSTWO :=
  FCJOINE.unitProof_FCJOINE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Proposition 11.30, part 2 of 3. -/
theorem Proposition_11_30_b : ROTLEV.ONEMAP :=
  ROTLEV.unitProof_ROTLEV.2.1

/-- Proposition 11.30, part 3 of 3. -/
theorem Proposition_11_30_c : FUSSLEM.MAPS :=
  FUSSLEM.unitProof_FUSSLEM.1

/-- Lemma 11.31. -/
theorem Lemma_11_31 : FUSSLEM.L1131 :=
  FUSSLEM.unitProof_FUSSLEM.2.2.1

/-- Lemma 11.32. -/
theorem Lemma_11_32 : FUSSLEM.L1132 :=
  FUSSLEM.unitProof_FUSSLEM.2.2.2.2.1

/-- Lemma 11.33. -/
theorem Lemma_11_33 : FUSSLEM.L1133 :=
  FUSSLEM.unitProof_FUSSLEM.2.2.2.2.2.2

/-- Theorem 11.34 (fixed parking functions), part 1 of 2. -/
theorem Theorem_11_34_a : JOIN68.VI_9_4 :=
  JOIN68.unitProof_JOIN68.2.2.2.2.1

/-- Theorem 11.34 (fixed parking functions), part 2 of 2. -/
theorem Theorem_11_34_b : type_of% NCCount.unit_NCFULL_explicit :=
  NCCount.unit_NCFULL_explicit

/-- Theorem 11.35, part 2 of 3. -/
theorem Theorem_11_35_b : FUSSNP.UNIT_FUSSNP :=
  FUSSNP.unitProof_FUSSNP

/-- Lemma 11.36. -/
theorem Lemma_11_36 : FUSSARM.L1136 :=
  FUSSARM.unitProof_FUSSARM.2.2.1

/-- Lemma 11.37. -/
theorem Lemma_11_37 : FUSSARM.L1137 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.1

/-- Lemma 11.38. -/
theorem Lemma_11_38 : FUSSARM.L1138 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.1

/-- Lemma 11.39. -/
theorem Lemma_11_39 : FUSSARM.L1139 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.1

/-- Lemma 11.40. -/
theorem Lemma_11_40 : FUSSARM.L1140 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.2.1

/-- Lemma 11.41. -/
theorem Lemma_11_41 : FUSSARM.L1141 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.2.2.1

/-- Lemma 11.42. -/
theorem Lemma_11_42 : FUSSARM.L1142 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.2.2.2.1

/-- Lemma 11.43. -/
theorem Lemma_11_43 : FUSSARM.L1143 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.2.2.2.2.1

/-- Proposition 11.44. -/
theorem Proposition_11_44 : FUSSARM.P1144 :=
  FUSSARM.unitProof_FUSSARM.2.2.2.2.2.2.2.2.2.2.2.1

/-- Theorem 12.1. -/
theorem Theorem_12_1 : FANUNIQ.FANDET :=
  FANUNIQ.unitProof_FANUNIQ.1

/-- Definition 12.2. Here: the clause `LabFan` of this theorem. -/
theorem Definition_12_2 : FANUNIQ.UNIT_FANUNIQ :=
  FANUNIQ.unitProof_FANUNIQ

/-- Theorem 12.3 (uniqueness), part 1 of 3. -/
theorem Theorem_12_3_a : FANUNIQ.LABUNIQ :=
  FANUNIQ.unitProof_FANUNIQ.2

/-- Lemma VI.2, part 1 of 3. -/
theorem Lemma_VI_2_a : CLBOUND.UNIT_CLBOUND :=
  CLBOUND.unitProof_CLBOUND

/-- Lemma VI.2, part 2 of 3. -/
theorem Lemma_VI_2_b : CLSOL.UNIT_CLSOL :=
  CLSOL.unitProof_CLSOL

/-- Lemma VI.2, part 3 of 3. Here: the clause `ClSol4` of this theorem. -/
theorem Lemma_VI_2_c : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.3. -/
theorem Lemma_VI_3 : CLBOUND.UNIT_CLBOUND :=
  CLBOUND.unitProof_CLBOUND

/-- Lemma VI.5. Here: the clause `ClCS` of this theorem. -/
theorem Lemma_VI_5 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.6. Here: the clause `ClCS` of this theorem. -/
theorem Lemma_VI_6 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.7. Here: the clause `ClCS` of this theorem. -/
theorem Lemma_VI_7 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.8, part 1 of 3. -/
theorem Proposition_VI_8_a : CLBOUND.UNIT_CLBOUND :=
  CLBOUND.unitProof_CLBOUND

/-- Proposition VI.8, part 2 of 3. Here: the clause `ClEdge` of this theorem. -/
theorem Proposition_VI_8_b : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.8, part 3 of 3. -/
theorem Proposition_VI_8_c : CLHREAL.UNIT_CLHREAL :=
  CLHREAL.unitProof_CLHREAL

/-- Proposition VI.9. -/
theorem Proposition_VI_9 : CLORTH.UNIT_CLORTH :=
  CLORTH.unitProof_CLORTH

/-- Proposition VI.10. -/
theorem Proposition_VI_10 : CLHREAL.UNIT_CLHREAL :=
  CLHREAL.unitProof_CLHREAL

/-- Lemma VI.12. Here: the clause `ClUniq` of this theorem. -/
theorem Lemma_VI_12 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.13, part 1 of 3. -/
theorem Proposition_VI_13_a : CLNUM.UNIT_CLNUM :=
  CLNUM.unitProof_CLNUM

/-- Proposition VI.13, part 2 of 3. -/
theorem Proposition_VI_13_b : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Proposition VI.13, part 3 of 3. -/
theorem Proposition_VI_13_c : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Proposition VI.14. Here: the clause `S_gen` of this theorem. -/
theorem Proposition_VI_14 : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Proposition VI.15. Here: the clause `ClReal` of this theorem. -/
theorem Proposition_VI_15 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.16. Here: the clause `ClBd` of this theorem. -/
theorem Lemma_VI_16 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.17. Here: the clause `ClBd` of this theorem. -/
theorem Lemma_VI_17 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.18. Here: the clause `ClBd` of this theorem. -/
theorem Proposition_VI_18 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.19. Here: the clause `ClFlow` of this theorem. -/
theorem Proposition_VI_19 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.20. Here: the clause `ClSpread` of this theorem. -/
theorem Lemma_VI_20 : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.21. -/
theorem Lemma_VI_21 : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Proposition VI.22, part 1 of 2. Here: the clause `ClJoinE` of this theorem. -/
theorem Proposition_VI_22_a : FLISO7.UNIT_FLISO7 :=
  FLISO7.unitProof_FLISO7

/-- Proposition VI.22, part 2 of 2. Here: the clause `ClJoin` of this theorem. -/
theorem Proposition_VI_22_b : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Proposition VI.23, part 1 of 3. -/
theorem Proposition_VI_23_a : CLBOUND.UNIT_CLBOUND :=
  CLBOUND.unitProof_CLBOUND

/-- Proposition VI.23, part 2 of 3. -/
theorem Proposition_VI_23_b : CLORTH.UNIT_CLORTH :=
  CLORTH.unitProof_CLORTH

/-- Proposition VI.23, part 3 of 3. Here: the clause `FaceAll` of this theorem. -/
theorem Proposition_VI_23_c : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Lemma VI.24. Here: the clause `EndsAll` of this theorem. -/
theorem Lemma_VI_24 : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Lemma VI.25, part 1 of 2. Here: the clause `PlaneAll` of this theorem. -/
theorem Lemma_VI_25_a : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Lemma VI.25, part 2 of 2. -/
theorem Lemma_VI_25_b : CLSLICE.UNIT_CLSLICE2 :=
  CLSLICE.unitProof_CLSLICE2

/-- Lemma VI.26. Here: the clause `RankTwoAll` of this theorem. -/
theorem Lemma_VI_26 : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Lemma VI.27. Here: the clause `ClSlice` of this theorem. -/
theorem Lemma_VI_27 : FLISO7.UNIT_FLISO7 :=
  FLISO7.unitProof_FLISO7

/-- Theorem VI.28, part 1 of 3. Here: the clause `BaseAll` of this theorem. -/
theorem Theorem_VI_28_a : FLISO4.UNIT_FLISO4 :=
  FLISO4.unitProof_FLISO4

/-- Theorem VI.28, part 2 of 3. Here: the clause `S26` of this theorem; the clause `S29` of this theorem. -/
theorem Theorem_VI_28_b : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Theorem VI.28, part 3 of 3. Here: the clause `ClBase` of this theorem. -/
theorem Theorem_VI_28_c : FLISO1.UNIT_FLISO1 :=
  FLISO1.unitProof_FLISO1

/-- Lemma VI.29. Here: the clause `TwistAll` of this theorem. -/
theorem Lemma_VI_29 : FLISO8.UNIT_FLISO8 :=
  FLISO8.unitProof_FLISO8

/-- Lemma VI.30. Here: the clause `S25` of this theorem. -/
theorem Lemma_VI_30 : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Lemma VI.31. Here: the clause `S26` of this theorem; the clause `ContLaw` of this theorem. -/
theorem Lemma_VI_31 : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Proposition VI.32. Here: the clause `S27` of this theorem. -/
theorem Proposition_VI_32 : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Proposition VI.33. Here: the clause `S_disc` of this theorem. -/
theorem Proposition_VI_33 : FLISO5.UNIT_FLISO5 :=
  FLISO5.unitProof_FLISO5

/-- Theorem VI.34. Here: the clause `S29` of this theorem; the clause `S26` of this theorem. -/
theorem Theorem_VI_34 : FLISO2.UNIT_FLISO2 :=
  FLISO2.unitProof_FLISO2

/-- Theorem VI.35. Here: the clause `S_walls` of this theorem. -/
theorem Theorem_VI_35 : FLISO5.UNIT_FLISO5 :=
  FLISO5.unitProof_FLISO5

/-- Lemma VI.36. Here: the clause `S_W` of this theorem. -/
theorem Lemma_VI_36 : FLISO6.UNIT_FLISO6 :=
  FLISO6.unitProof_FLISO6

/-- Lemma VI.37. Here: the clause `S_charts` of this theorem. -/
theorem Lemma_VI_37 : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Lemma VI.38. Here: the clause `S_flat` of this theorem. -/
theorem Lemma_VI_38 : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Proposition VI.39, part 1 of 2. Here: the clause `S_family` of this theorem. -/
theorem Proposition_VI_39_a : FLISO5.UNIT_FLISO5 :=
  FLISO5.unitProof_FLISO5

/-- Proposition VI.39, part 2 of 2. Here: the clause `S_glue` of this theorem. -/
theorem Proposition_VI_39_b : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Lemma VI.40. Here: the clause `S_rows` of this theorem. -/
theorem Lemma_VI_40 : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Lemma VI.41. Here: the clause `S_loop` of this theorem. -/
theorem Lemma_VI_41 : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Theorem VI.42. Here: the clause `S_cover` of this theorem. -/
theorem Theorem_VI_42 : FLISO6.UNIT_FLISO6 :=
  FLISO6.unitProof_FLISO6

/-- Theorem VI.43, part 1 of 2. Here: the clause `S_sheet` of this theorem. -/
theorem Theorem_VI_43_a : FLISO3.UNIT_FLISO3 :=
  FLISO3.unitProof_FLISO3

/-- Theorem VI.43, part 2 of 2. Here: the clause `S_family` of this theorem. -/
theorem Theorem_VI_43_b : FLISO5.UNIT_FLISO5 :=
  FLISO5.unitProof_FLISO5

/-- Lemma VI.44, part 1 of 3. Here: the clause `RankOneAll` of this theorem. -/
theorem Lemma_VI_44_a : FLISO8.UNIT_FLISO8 :=
  FLISO8.unitProof_FLISO8

/-- Lemma VI.44, part 2 of 3. -/
theorem Lemma_VI_44_b : HOLA1.UNIT_HOLA1 :=
  HOLA1.unitProof_HOLA1

/-- Lemma VI.44, part 3 of 3. -/
theorem Lemma_VI_44_c : CLMFD.UNIT_CLMFD :=
  CLMFD.unitProof_CLMFD

/-! ## Wider forms

These theorems are for statements that the two papers print in a wider form than the earlier version of the text. The hand proof and the comparison with the printed text are in the comments of the file that has the proof. -/

/-- Time reversal of two m-clusters, m >= 1. -/
theorem Reversal : FANMREV.REV :=
  FANMREV.unitProof_FANMREV

/-- Two m-clusters with condition (1), m >= 2: window lemma (`WINDOW`), inverse matrix (`MATW`), characteristic polynomial (`CHARW`), cut spaces (`CUTW`); and the definitions of the cut spaces and of the clusters at m = 1 (`BRIDGE`, `LIFTS`). -/
theorem Cut_spaces_m : MLWEAK.UNIT_MLWEAK :=
  MLWEAK.unitProof_MLWEAK

/-- Characteristic polynomial for two m-clusters with condition (1), m >= 2, all real q. -/
theorem Characteristic_polynomial_m : FANPHASE.UNIT_CHARCL :=
  FANPHASE.unitProof_CHARCL

/-- The two time bounds of the canonical decompositions, m >= 1. -/
theorem Time_bounds : FANTIMES.UNIT_TIMES :=
  FANTIMES.unitProof_TIMES

/-- Sign law with a phase, m >= 2. -/
theorem Phase_law_m : FANPHASE.UNIT_PHASEM :=
  FANPHASE.unitProof_PHASEM

/-- Real points of a cone, m = 1. -/
theorem Real_points_one : FANCOMP.REALPTS :=
  FANCOMP.unitProof_FANCOMP.1

/-- The maximal cones at a generic real point, m = 1. -/
theorem Star_one : FANCOMP.STAR1 :=
  FANCOMP.unitProof_FANCOMP.2

/-- Trace on an orbit complex over a flat, m = 1, with the relation only over the flat. -/
theorem Trace_over_flat : FANMTR.TRACEY :=
  FANMTR.unitProof_FANMTR

/-- Twisted rotations, m >= 2: orbit complex of one map. -/
theorem Twisted_rotations_m : TWLEV.TWONEMAP :=
  TWLEV.unitProof_TWLEV.1

/-- Twisted rotations, m >= 2: trace on the top homology. -/
theorem Twisted_trace_m : TWLEV.TWWHOLE :=
  TWLEV.unitProof_TWLEV.2.1

/-- Reducible groups: automorphisms that permute the components, with return maps of the general form. -/
theorem Reducible_groups : FANRED.UNIT_FANRED :=
  FANRED.unitProof_FANRED

/-- The row of N on the Perron vector, m >= 1. -/
theorem Perron_row : FANMONE.L1139 :=
  FANMONE.proof_L1139

/-- The numbers B_j and P_j, m >= 1. -/
theorem Recursions : FANMONE.L1142 :=
  FANMONE.proof_L1142

/-- The positive test vector, m >= 1 (existence). -/
theorem Test_vector : FANMONE.P1144 :=
  FANMONE.proof_P1144

/-! ## Theorems of release cluster-fan-v1.1

These theorems are for statements that are new or stronger in the present text of the two papers. The hand proof and the comparison with the text are in the comments of the file that has the proof. -/

/-- Orbit complexes of all elements of the dihedral group, m = 1: homotopy Cohen-Macaulay, links are wedges of spheres. -/
theorem Dihedral_homotopy : REFLH.DIHH :=
  REFLH.dihh

/-- The two reflections, m = 1: homotopy Cohen-Macaulay, links are wedges of spheres, sum of the dimensions. -/
theorem Reflections_homotopy : REFLH.THMCH :=
  REFLH.thmch

/-- Isometries that normalize W: the two orbit complexes are homotopy Cohen-Macaulay. -/
theorem Isometries_homotopy : REFLH.T68H :=
  REFLH.t68h

/-- Reflections at even levels m >= 2: homotopy Cohen-Macaulay, links are wedges of spheres. -/
theorem Even_levels_homotopy : REFLH.EVENH :=
  REFLH.evenh

/-- Type A_3, m >= 2: the polytopes with the heights 1, b, 1. -/
theorem Type_A3_polytopal : A3POLY.UNIT_A3POLY :=
  A3POLY.unitProof_A3POLY

/-- Rigid types: only a point has a normal fan that the fan refines. -/
theorem Coarser_fans : QPOINT.UNIT_QPOINT :=
  QPOINT.unitProof_QPOINT

/-- The stabilizer of a point, from the coordinates of its image. -/
theorem Stabilizer_rank : QRANK.UNIT_QRANK :=
  QRANK.unitProof_QRANK

/-! ## Theorems of release cluster-fan-v1.2

These theorems are for printed statements, or parts of them, that had no Lean theorem in the earlier releases. The hand proof and the comparison with the text are in the comments of the file that has the proof. -/

/-- Linked pairs and the symmetries, m = 1: fan paper Lemma 5.14 (3) and (4), geometry paper Lemma 2.12 (3) and (4). -/
theorem Linked_pairs : LINKONE.UNIT_LINKONE :=
  LINKONE.unitProof_LINKONE

/-- One rotation for a set of rotations, m = 1, every flat Y: fan paper Lemma 8.4. -/
theorem One_rotation : ONEMAPONE.LEM84 :=
  ONEMAPONE.lem84

section
open F1 F16 F74 F18 FANPLACE FANJOIN FANLINKD FANGAP

attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

/-- The link of the vertex of a negative simple root: geometry paper Lemma 2.30. -/
theorem Negative_simple_link (hM : IsIrreducible M) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (i : B) (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B)
    (hcomp : IsComps χ i Q e) (ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ) (hω' : ∀ j, IsFundamentalWeights (Q j).M (ω' j)) (p : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hp : IsProjJ M i p) :
    (⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩ : CPFVtx B) ∈ verts (cpf cs χ) ∧
    {D : Set (B →₀ ℝ) | ∃ C, F74.IsCluster χ C ∧ -simpleRoot i ∈ C ∧ D = (C : Set (B →₀ ℝ)) \ {-simpleRoot i}} =
      {D | ∃ F : ∀ j, Finset ((Q j).B →₀ ℝ), (∀ j, F74.IsCluster (Q j).chi (F j)) ∧ D = ⋃ j, Finsupp.mapDomain (e j) '' (F j : Set ((Q j).B →₀ ℝ))} ∧
    ((∀ u ∈ F16.parabolic cs {k | k ≠ i}, ∀ v, p (ρ u v) = ρ u (p v)) ∧ p (lamb χ ω (-simpleRoot i)) = 0 ∧
      ∀ j, ∀ b ∈ aPos (Q j).cs, p (lamb χ ω (Finsupp.mapDomain (e j) b)) = Finsupp.mapDomain (e j) (lamb (Q j).chi (ω' j) b)) ∧
    (∀ v, v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}) ↔ ∃ b, AlmostPosJ Q e b ∧ ∃ g ∈ F16.parabolic cs {k | k ≠ i}, v = ⟨b, ρ g (lamb χ ω b)⟩) ∧
    ∃ Ψ : CPFVtx B → CPFVtx B, (∀ b, AlmostPosJ Q e b → ∀ g ∈ F16.parabolic cs {k | k ≠ i}, Ψ ⟨b, ρ g (lamb χ ω b)⟩ = ⟨b, ρ g (p (lamb χ ω b))⟩) ∧
      Set.BijOn Ψ (verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩})) (verts (cpfJ Q e)) ∧
      (∀ t ⊆ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}), t ∈ link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩} ↔ t.image Ψ ∈ cpfJ Q e) ∧
      ∀ g ∈ F16.parabolic cs {k | k ≠ i}, ∀ v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}),
        act cs g v ∈ verts (link (cpf cs χ) {⟨-simpleRoot i, lamb χ ω (-simpleRoot i)⟩}) ∧ Ψ (act cs g v) = act cs g (Ψ v) :=
  FANGAP.link_of_negative_simple cs χ hM ω hω i r Q e hcomp ω' hω' p hp

/-- The data in the hypotheses of Negative_simple_link exist. -/
theorem Negative_simple_link_data (hM : IsIrreducible M) (i : B) :
    (∃ ω, IsFundamentalWeights M ω) ∧ (∃ p, IsProjJ M i p) ∧ ∃ (r : ℕ) (Q : Fin r → CoxFactor) (e : ∀ j, (Q j).B → B), IsComps χ i Q e ∧ ∃ ω' : ∀ j, (Q j).B → (Q j).B →₀ ℝ, ∀ j, IsFundamentalWeights (Q j).M (ω' j) :=
  FANGAP.link_data_exist cs χ hM i

end

end ClusterFan
