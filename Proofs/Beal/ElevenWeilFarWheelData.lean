module

public import Proofs.Beal.ElevenWeilFarWheel
public import Proofs.Beal.ElevenWeilLatePowerData
public import Proofs.Beal.ElevenWeilWheelPeriod
import Proofs.Beal.ElevenWeilFarWeights

/-! # The signed tail beyond four million

All interior boundaries are multiples of 30030. Each upper weight is checked
at the left endpoint, where the decreasing weight is largest. The wheel
discount is applied only to complete signed degree-one fibers.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilFarWheelData

open NumberField ElevenSignedTail ElevenWeilInterface ElevenWeilFarWheel ElevenWeilWheelPeriod
open ElevenWeilWeightBounds ElevenWeilPrimeWeight ElevenWeilShape ElevenWeilAutocorrelation

set_option Elab.async false
set_option maxRecDepth 4000

private theorem firstWeight (p : ℕ) : primeWeight b15Width p 1 = scalarWeight (p : ℝ) := by
  rw [primeWeight_eq_scalar_div (by decide : 0 < 1)]
  simp

private theorem valid_step {a : ℕ} {b : Bin} {rest : List Bin} (ha : 4 ≤ a) (hab : a ≤ b.hi)
    (h : scalarWeight (a : ℝ) ≤ (b.upper : ℝ)) (hr : Valid (primeWeight b15Width) b.hi rest) :
    Valid (primeWeight b15Width) a (b :: rest) := by
  have hw := primeWeight_nonneg b15Width a 1
  rw [firstWeight] at hw
  refine ⟨hab, by exact_mod_cast hw.trans h, ?_, hr⟩
  intro p hp _
  obtain ⟨hap, _⟩ := Finset.mem_Ioc.mp hp
  refine ⟨primeWeight_nonneg _ _ _, ?_⟩
  rw [firstWeight]
  exact (scalarWeight_antitoneOn (by exact_mod_cast ha : (4 : ℝ) ≤ a)
    (by exact_mod_cast ha.trans hap.le : (4 : ℝ) ≤ p) (by exact_mod_cast hap.le)).trans h

private def bin_4000000 : Bin := ⟨4174170, (858053611379/1000000000000000000)⟩

private def bin_4174170 : Bin := ⟨4354350, (808499603133/1000000000000000000)⟩

private def bin_4354350 : Bin := ⟨4534530, (190525420287/250000000000000000)⟩

private def bin_4534530 : Bin := ⟨4714710, (720009965641/1000000000000000000)⟩

private def bin_4714710 : Bin := ⟨4894890, (136336073277/200000000000000000)⟩

private def bin_4894890 : Bin := ⟨5165160, (129330906639/200000000000000000)⟩

private def bin_5165160 : Bin := ⟨5435430, (599476464073/1000000000000000000)⟩

private def bin_5435430 : Bin := ⟨5705700, (69723821621/125000000000000000)⟩

private def bin_5705700 : Bin := ⟨5975970, (26036779521/50000000000000000)⟩

private def bin_5975970 : Bin := ⟨6306300, (60952168159/125000000000000000)⟩

private def bin_6306300 : Bin := ⟨6666660, (451669648237/1000000000000000000)⟩

private def bin_6666660 : Bin := ⟨7027020, (83446296539/200000000000000000)⟩

private def bin_7027020 : Bin := ⟨7387380, (386953419619/1000000000000000000)⟩

private def bin_7387380 : Bin := ⟨7807800, (36016098651/100000000000000000)⟩

private def bin_7807800 : Bin := ⟨8258250, (166297382723/500000000000000000)⟩

private def bin_8258250 : Bin := ⟨8708700, (2453932283/8000000000000000)⟩

private def bin_8708700 : Bin := ⟨9189180, (28405555531/100000000000000000)⟩

private def bin_9189180 : Bin := ⟨9729720, (262764844347/1000000000000000000)⟩

private def bin_9729720 : Bin := ⟨10270260, (241796950211/1000000000000000000)⟩

private def bin_10270260 : Bin := ⟨10840830, (223453806477/1000000000000000000)⟩

private def bin_10840830 : Bin := ⟨11471460, (41291114959/200000000000000000)⟩

private def bin_11471460 : Bin := ⟨12102090, (190014277593/1000000000000000000)⟩

private def bin_12102090 : Bin := ⟨12822810, (175620065971/1000000000000000000)⟩

private def bin_12822810 : Bin := ⟨13543530, (161243188531/1000000000000000000)⟩

private def bin_13543530 : Bin := ⟨14354340, (148699566271/1000000000000000000)⟩

private def bin_14354340 : Bin := ⟨15165150, (136394342119/1000000000000000000)⟩

private def bin_15165150 : Bin := ⟨16066050, (125670532139/1000000000000000000)⟩

private def bin_16066050 : Bin := ⟨16996980, (11528319621/100000000000000000)⟩

private def bin_16996980 : Bin := ⟨17987970, (13243029971/125000000000000000)⟩

private def bin_17987970 : Bin := ⟨19039020, (97285534157/1000000000000000000)⟩

private def bin_19039020 : Bin := ⟨20150130, (44646754943/500000000000000000)⟩

private def bin_20150130 : Bin := ⟨21321300, (20485811859/250000000000000000)⟩

private def bin_21321300 : Bin := ⟨22582560, (15040453373/200000000000000000)⟩

private def bin_22582560 : Bin := ⟨23933910, (34446676671/500000000000000000)⟩

private def bin_23933910 : Bin := ⟨25345320, (12606449347/200000000000000000)⟩

private def bin_25345320 : Bin := ⟨26846820, (28862326619/500000000000000000)⟩

private def bin_26846820 : Bin := ⟨28438410, (52826972569/1000000000000000000)⟩

private def bin_28438410 : Bin := ⟨30120090, (2416336297/50000000000000000)⟩

private def bin_30120090 : Bin := ⟨31921890, (5525693677/125000000000000000)⟩

private def bin_31921890 : Bin := ⟨33843810, (1009551129/25000000000000000)⟩

private def bin_33843810 : Bin := ⟨35855820, (2303498243/62500000000000000)⟩

private def bin_35855820 : Bin := ⟨38738700, (4208013491/125000000000000000)⟩

private def bin_38738700 : Bin := ⟨41861820, (29802732431/1000000000000000000)⟩

private def bin_41861820 : Bin := ⟨45225180, (13179793091/500000000000000000)⟩

private def bin_45225180 : Bin := ⟨48888840, (2330902901/100000000000000000)⟩

private def bin_48888840 : Bin := ⟨52852800, (10289017367/500000000000000000)⟩

private def bin_52852800 : Bin := ⟨57147090, (2269132537/125000000000000000)⟩

private def bin_57147090 : Bin := ⟨61801740, (15998980277/1000000000000000000)⟩

private def bin_61801740 : Bin := ⟨66816750, (704324651/50000000000000000)⟩

private def bin_66816750 : Bin := ⟨72282210, (2479904789/200000000000000000)⟩

private def bin_72282210 : Bin := ⟨78228150, (10895910373/1000000000000000000)⟩

private def bin_78228150 : Bin := ⟨84654570, (9560708767/1000000000000000000)⟩

private def bin_84654570 : Bin := ⟨91561470, (8384084973/1000000000000000000)⟩

private def bin_91561470 : Bin := ⟨99038940, (1838220007/250000000000000000)⟩

private def bin_99038940 : Bin := ⟨109249140, (3221311081/500000000000000000)⟩

private def bin_109249140 : Bin := ⟨120540420, (5455437297/1000000000000000000)⟩

private def bin_120540420 : Bin := ⟨133002870, (4611617089/1000000000000000000)⟩

private def bin_133002870 : Bin := ⟨146756610, (3892838383/1000000000000000000)⟩

private def bin_146756610 : Bin := ⟨161921760, (1640703441/500000000000000000)⟩

private def bin_161921760 : Bin := ⟨178678500, (690591707/250000000000000000)⟩

private def bin_178678500 : Bin := ⟨201140940, (580356213/250000000000000000)⟩

private def bin_201140940 : Bin := ⟨226396170, (1879533993/1000000000000000000)⟩

private def bin_226396170 : Bin := ⟨254834580, (379659907/250000000000000000)⟩

private def bin_254834580 : Bin := ⟨286906620, (1224007511/1000000000000000000)⟩

private def bin_286906620 : Bin := ⟨322972650, (19673889/20000000000000000)⟩

private def bin_322972650 : Bin := ⟨370900530, (197175311/250000000000000000)⟩

private def bin_370900530 : Bin := ⟨425945520, (1897359/3125000000000000)⟩

private def bin_425945520 : Bin := ⟨489218730, (465569459/1000000000000000000)⟩

private def bin_489218730 : Bin := ⟨573032460, (88863213/250000000000000000)⟩

private def bin_573032460 : Bin := ⟨684714030, (259805857/1000000000000000000)⟩

private def bin_684714030 : Bin := ⟨818167350, (181221943/1000000000000000000)⟩

private def bin_818167350 : Bin := ⟨997146150, (125365009/1000000000000000000)⟩

private def bin_997146150 : Bin := ⟨1239638400, (82377541/1000000000000000000)⟩

private def bin_1239638400 : Bin := ⟨1571980410, (10234819/200000000000000000)⟩

private def bin_1571980410 : Bin := ⟨2073931860, (29876893/1000000000000000000)⟩

private def bin_2073931860 : Bin := ⟨2846783940, (15505933/1000000000000000000)⟩

private def bin_2846783940 : Bin := ⟨4146872730, (7016711/1000000000000000000)⟩

private def bin_4146872730 : Bin := ⟨6802906110, (2542573/1000000000000000000)⟩

private def bin_6802906110 : Bin := ⟨14153889750, (56873/100000000000000000)⟩

private def bin_14153889750 : Bin := ⟨58952625459, (17913/500000000000000000)⟩

private def tail_58952625459 : List Bin := []
private theorem valid_58952625459 : Valid (primeWeight b15Width) 58952625459 tail_58952625459 := by trivial

private def tail_14153889750 : List Bin := bin_14153889750 :: tail_58952625459
private theorem valid_14153889750 : Valid (primeWeight b15Width) 14153889750 tail_14153889750 :=
  valid_step (b := bin_14153889750) (by decide) (by decide) ElevenWeilFarWeights.upper_14153889750 valid_58952625459

private def tail_6802906110 : List Bin := bin_6802906110 :: tail_14153889750
private theorem valid_6802906110 : Valid (primeWeight b15Width) 6802906110 tail_6802906110 :=
  valid_step (b := bin_6802906110) (by decide) (by decide) ElevenWeilFarWeights.upper_6802906110 valid_14153889750

private def tail_4146872730 : List Bin := bin_4146872730 :: tail_6802906110
private theorem valid_4146872730 : Valid (primeWeight b15Width) 4146872730 tail_4146872730 :=
  valid_step (b := bin_4146872730) (by decide) (by decide) ElevenWeilFarWeights.upper_4146872730 valid_6802906110

private def tail_2846783940 : List Bin := bin_2846783940 :: tail_4146872730
private theorem valid_2846783940 : Valid (primeWeight b15Width) 2846783940 tail_2846783940 :=
  valid_step (b := bin_2846783940) (by decide) (by decide) ElevenWeilFarWeights.upper_2846783940 valid_4146872730

private def tail_2073931860 : List Bin := bin_2073931860 :: tail_2846783940
private theorem valid_2073931860 : Valid (primeWeight b15Width) 2073931860 tail_2073931860 :=
  valid_step (b := bin_2073931860) (by decide) (by decide) ElevenWeilFarWeights.upper_2073931860 valid_2846783940

private def tail_1571980410 : List Bin := bin_1571980410 :: tail_2073931860
private theorem valid_1571980410 : Valid (primeWeight b15Width) 1571980410 tail_1571980410 :=
  valid_step (b := bin_1571980410) (by decide) (by decide) ElevenWeilFarWeights.upper_1571980410 valid_2073931860

private def tail_1239638400 : List Bin := bin_1239638400 :: tail_1571980410
private theorem valid_1239638400 : Valid (primeWeight b15Width) 1239638400 tail_1239638400 :=
  valid_step (b := bin_1239638400) (by decide) (by decide) ElevenWeilFarWeights.upper_1239638400 valid_1571980410

private def tail_997146150 : List Bin := bin_997146150 :: tail_1239638400
private theorem valid_997146150 : Valid (primeWeight b15Width) 997146150 tail_997146150 :=
  valid_step (b := bin_997146150) (by decide) (by decide) ElevenWeilFarWeights.upper_997146150 valid_1239638400

private def tail_818167350 : List Bin := bin_818167350 :: tail_997146150
private theorem valid_818167350 : Valid (primeWeight b15Width) 818167350 tail_818167350 :=
  valid_step (b := bin_818167350) (by decide) (by decide) ElevenWeilFarWeights.upper_818167350 valid_997146150

private def tail_684714030 : List Bin := bin_684714030 :: tail_818167350
private theorem valid_684714030 : Valid (primeWeight b15Width) 684714030 tail_684714030 :=
  valid_step (b := bin_684714030) (by decide) (by decide) ElevenWeilFarWeights.upper_684714030 valid_818167350

private def tail_573032460 : List Bin := bin_573032460 :: tail_684714030
private theorem valid_573032460 : Valid (primeWeight b15Width) 573032460 tail_573032460 :=
  valid_step (b := bin_573032460) (by decide) (by decide) ElevenWeilFarWeights.upper_573032460 valid_684714030

private def tail_489218730 : List Bin := bin_489218730 :: tail_573032460
private theorem valid_489218730 : Valid (primeWeight b15Width) 489218730 tail_489218730 :=
  valid_step (b := bin_489218730) (by decide) (by decide) ElevenWeilFarWeights.upper_489218730 valid_573032460

private def tail_425945520 : List Bin := bin_425945520 :: tail_489218730
private theorem valid_425945520 : Valid (primeWeight b15Width) 425945520 tail_425945520 :=
  valid_step (b := bin_425945520) (by decide) (by decide) ElevenWeilFarWeights.upper_425945520 valid_489218730

private def tail_370900530 : List Bin := bin_370900530 :: tail_425945520
private theorem valid_370900530 : Valid (primeWeight b15Width) 370900530 tail_370900530 :=
  valid_step (b := bin_370900530) (by decide) (by decide) ElevenWeilFarWeights.upper_370900530 valid_425945520

private def tail_322972650 : List Bin := bin_322972650 :: tail_370900530
private theorem valid_322972650 : Valid (primeWeight b15Width) 322972650 tail_322972650 :=
  valid_step (b := bin_322972650) (by decide) (by decide) ElevenWeilFarWeights.upper_322972650 valid_370900530

private def tail_286906620 : List Bin := bin_286906620 :: tail_322972650
private theorem valid_286906620 : Valid (primeWeight b15Width) 286906620 tail_286906620 :=
  valid_step (b := bin_286906620) (by decide) (by decide) ElevenWeilFarWeights.upper_286906620 valid_322972650

private def tail_254834580 : List Bin := bin_254834580 :: tail_286906620
private theorem valid_254834580 : Valid (primeWeight b15Width) 254834580 tail_254834580 :=
  valid_step (b := bin_254834580) (by decide) (by decide) ElevenWeilFarWeights.upper_254834580 valid_286906620

private def tail_226396170 : List Bin := bin_226396170 :: tail_254834580
private theorem valid_226396170 : Valid (primeWeight b15Width) 226396170 tail_226396170 :=
  valid_step (b := bin_226396170) (by decide) (by decide) ElevenWeilFarWeights.upper_226396170 valid_254834580

private def tail_201140940 : List Bin := bin_201140940 :: tail_226396170
private theorem valid_201140940 : Valid (primeWeight b15Width) 201140940 tail_201140940 :=
  valid_step (b := bin_201140940) (by decide) (by decide) ElevenWeilFarWeights.upper_201140940 valid_226396170

private def tail_178678500 : List Bin := bin_178678500 :: tail_201140940
private theorem valid_178678500 : Valid (primeWeight b15Width) 178678500 tail_178678500 :=
  valid_step (b := bin_178678500) (by decide) (by decide) ElevenWeilFarWeights.upper_178678500 valid_201140940

private def tail_161921760 : List Bin := bin_161921760 :: tail_178678500
private theorem valid_161921760 : Valid (primeWeight b15Width) 161921760 tail_161921760 :=
  valid_step (b := bin_161921760) (by decide) (by decide) ElevenWeilFarWeights.upper_161921760 valid_178678500

private def tail_146756610 : List Bin := bin_146756610 :: tail_161921760
private theorem valid_146756610 : Valid (primeWeight b15Width) 146756610 tail_146756610 :=
  valid_step (b := bin_146756610) (by decide) (by decide) ElevenWeilFarWeights.upper_146756610 valid_161921760

private def tail_133002870 : List Bin := bin_133002870 :: tail_146756610
private theorem valid_133002870 : Valid (primeWeight b15Width) 133002870 tail_133002870 :=
  valid_step (b := bin_133002870) (by decide) (by decide) ElevenWeilFarWeights.upper_133002870 valid_146756610

private def tail_120540420 : List Bin := bin_120540420 :: tail_133002870
private theorem valid_120540420 : Valid (primeWeight b15Width) 120540420 tail_120540420 :=
  valid_step (b := bin_120540420) (by decide) (by decide) ElevenWeilFarWeights.upper_120540420 valid_133002870

private def tail_109249140 : List Bin := bin_109249140 :: tail_120540420
private theorem valid_109249140 : Valid (primeWeight b15Width) 109249140 tail_109249140 :=
  valid_step (b := bin_109249140) (by decide) (by decide) ElevenWeilFarWeights.upper_109249140 valid_120540420

private def tail_99038940 : List Bin := bin_99038940 :: tail_109249140
private theorem valid_99038940 : Valid (primeWeight b15Width) 99038940 tail_99038940 :=
  valid_step (b := bin_99038940) (by decide) (by decide) ElevenWeilFarWeights.upper_99038940 valid_109249140

private def tail_91561470 : List Bin := bin_91561470 :: tail_99038940
private theorem valid_91561470 : Valid (primeWeight b15Width) 91561470 tail_91561470 :=
  valid_step (b := bin_91561470) (by decide) (by decide) ElevenWeilFarWeights.upper_91561470 valid_99038940

private def tail_84654570 : List Bin := bin_84654570 :: tail_91561470
private theorem valid_84654570 : Valid (primeWeight b15Width) 84654570 tail_84654570 :=
  valid_step (b := bin_84654570) (by decide) (by decide) ElevenWeilFarWeights.upper_84654570 valid_91561470

private def tail_78228150 : List Bin := bin_78228150 :: tail_84654570
private theorem valid_78228150 : Valid (primeWeight b15Width) 78228150 tail_78228150 :=
  valid_step (b := bin_78228150) (by decide) (by decide) ElevenWeilFarWeights.upper_78228150 valid_84654570

private def tail_72282210 : List Bin := bin_72282210 :: tail_78228150
private theorem valid_72282210 : Valid (primeWeight b15Width) 72282210 tail_72282210 :=
  valid_step (b := bin_72282210) (by decide) (by decide) ElevenWeilFarWeights.upper_72282210 valid_78228150

private def tail_66816750 : List Bin := bin_66816750 :: tail_72282210
private theorem valid_66816750 : Valid (primeWeight b15Width) 66816750 tail_66816750 :=
  valid_step (b := bin_66816750) (by decide) (by decide) ElevenWeilFarWeights.upper_66816750 valid_72282210

private def tail_61801740 : List Bin := bin_61801740 :: tail_66816750
private theorem valid_61801740 : Valid (primeWeight b15Width) 61801740 tail_61801740 :=
  valid_step (b := bin_61801740) (by decide) (by decide) ElevenWeilFarWeights.upper_61801740 valid_66816750

private def tail_57147090 : List Bin := bin_57147090 :: tail_61801740
private theorem valid_57147090 : Valid (primeWeight b15Width) 57147090 tail_57147090 :=
  valid_step (b := bin_57147090) (by decide) (by decide) ElevenWeilFarWeights.upper_57147090 valid_61801740

private def tail_52852800 : List Bin := bin_52852800 :: tail_57147090
private theorem valid_52852800 : Valid (primeWeight b15Width) 52852800 tail_52852800 :=
  valid_step (b := bin_52852800) (by decide) (by decide) ElevenWeilFarWeights.upper_52852800 valid_57147090

private def tail_48888840 : List Bin := bin_48888840 :: tail_52852800
private theorem valid_48888840 : Valid (primeWeight b15Width) 48888840 tail_48888840 :=
  valid_step (b := bin_48888840) (by decide) (by decide) ElevenWeilFarWeights.upper_48888840 valid_52852800

private def tail_45225180 : List Bin := bin_45225180 :: tail_48888840
private theorem valid_45225180 : Valid (primeWeight b15Width) 45225180 tail_45225180 :=
  valid_step (b := bin_45225180) (by decide) (by decide) ElevenWeilFarWeights.upper_45225180 valid_48888840

private def tail_41861820 : List Bin := bin_41861820 :: tail_45225180
private theorem valid_41861820 : Valid (primeWeight b15Width) 41861820 tail_41861820 :=
  valid_step (b := bin_41861820) (by decide) (by decide) ElevenWeilFarWeights.upper_41861820 valid_45225180

private def tail_38738700 : List Bin := bin_38738700 :: tail_41861820
private theorem valid_38738700 : Valid (primeWeight b15Width) 38738700 tail_38738700 :=
  valid_step (b := bin_38738700) (by decide) (by decide) ElevenWeilFarWeights.upper_38738700 valid_41861820

private def tail_35855820 : List Bin := bin_35855820 :: tail_38738700
private theorem valid_35855820 : Valid (primeWeight b15Width) 35855820 tail_35855820 :=
  valid_step (b := bin_35855820) (by decide) (by decide) ElevenWeilFarWeights.upper_35855820 valid_38738700

private def tail_33843810 : List Bin := bin_33843810 :: tail_35855820
private theorem valid_33843810 : Valid (primeWeight b15Width) 33843810 tail_33843810 :=
  valid_step (b := bin_33843810) (by decide) (by decide) ElevenWeilFarWeights.upper_33843810 valid_35855820

private def tail_31921890 : List Bin := bin_31921890 :: tail_33843810
private theorem valid_31921890 : Valid (primeWeight b15Width) 31921890 tail_31921890 :=
  valid_step (b := bin_31921890) (by decide) (by decide) ElevenWeilFarWeights.upper_31921890 valid_33843810

private def tail_30120090 : List Bin := bin_30120090 :: tail_31921890
private theorem valid_30120090 : Valid (primeWeight b15Width) 30120090 tail_30120090 :=
  valid_step (b := bin_30120090) (by decide) (by decide) ElevenWeilFarWeights.upper_30120090 valid_31921890

private def tail_28438410 : List Bin := bin_28438410 :: tail_30120090
private theorem valid_28438410 : Valid (primeWeight b15Width) 28438410 tail_28438410 :=
  valid_step (b := bin_28438410) (by decide) (by decide) ElevenWeilFarWeights.upper_28438410 valid_30120090

private def tail_26846820 : List Bin := bin_26846820 :: tail_28438410
private theorem valid_26846820 : Valid (primeWeight b15Width) 26846820 tail_26846820 :=
  valid_step (b := bin_26846820) (by decide) (by decide) ElevenWeilFarWeights.upper_26846820 valid_28438410

private def tail_25345320 : List Bin := bin_25345320 :: tail_26846820
private theorem valid_25345320 : Valid (primeWeight b15Width) 25345320 tail_25345320 :=
  valid_step (b := bin_25345320) (by decide) (by decide) ElevenWeilFarWeights.upper_25345320 valid_26846820

private def tail_23933910 : List Bin := bin_23933910 :: tail_25345320
private theorem valid_23933910 : Valid (primeWeight b15Width) 23933910 tail_23933910 :=
  valid_step (b := bin_23933910) (by decide) (by decide) ElevenWeilFarWeights.upper_23933910 valid_25345320

private def tail_22582560 : List Bin := bin_22582560 :: tail_23933910
private theorem valid_22582560 : Valid (primeWeight b15Width) 22582560 tail_22582560 :=
  valid_step (b := bin_22582560) (by decide) (by decide) ElevenWeilFarWeights.upper_22582560 valid_23933910

private def tail_21321300 : List Bin := bin_21321300 :: tail_22582560
private theorem valid_21321300 : Valid (primeWeight b15Width) 21321300 tail_21321300 :=
  valid_step (b := bin_21321300) (by decide) (by decide) ElevenWeilFarWeights.upper_21321300 valid_22582560

private def tail_20150130 : List Bin := bin_20150130 :: tail_21321300
private theorem valid_20150130 : Valid (primeWeight b15Width) 20150130 tail_20150130 :=
  valid_step (b := bin_20150130) (by decide) (by decide) ElevenWeilFarWeights.upper_20150130 valid_21321300

private def tail_19039020 : List Bin := bin_19039020 :: tail_20150130
private theorem valid_19039020 : Valid (primeWeight b15Width) 19039020 tail_19039020 :=
  valid_step (b := bin_19039020) (by decide) (by decide) ElevenWeilFarWeights.upper_19039020 valid_20150130

private def tail_17987970 : List Bin := bin_17987970 :: tail_19039020
private theorem valid_17987970 : Valid (primeWeight b15Width) 17987970 tail_17987970 :=
  valid_step (b := bin_17987970) (by decide) (by decide) ElevenWeilFarWeights.upper_17987970 valid_19039020

private def tail_16996980 : List Bin := bin_16996980 :: tail_17987970
private theorem valid_16996980 : Valid (primeWeight b15Width) 16996980 tail_16996980 :=
  valid_step (b := bin_16996980) (by decide) (by decide) ElevenWeilFarWeights.upper_16996980 valid_17987970

private def tail_16066050 : List Bin := bin_16066050 :: tail_16996980
private theorem valid_16066050 : Valid (primeWeight b15Width) 16066050 tail_16066050 :=
  valid_step (b := bin_16066050) (by decide) (by decide) ElevenWeilFarWeights.upper_16066050 valid_16996980

private def tail_15165150 : List Bin := bin_15165150 :: tail_16066050
private theorem valid_15165150 : Valid (primeWeight b15Width) 15165150 tail_15165150 :=
  valid_step (b := bin_15165150) (by decide) (by decide) ElevenWeilFarWeights.upper_15165150 valid_16066050

private def tail_14354340 : List Bin := bin_14354340 :: tail_15165150
private theorem valid_14354340 : Valid (primeWeight b15Width) 14354340 tail_14354340 :=
  valid_step (b := bin_14354340) (by decide) (by decide) ElevenWeilFarWeights.upper_14354340 valid_15165150

private def tail_13543530 : List Bin := bin_13543530 :: tail_14354340
private theorem valid_13543530 : Valid (primeWeight b15Width) 13543530 tail_13543530 :=
  valid_step (b := bin_13543530) (by decide) (by decide) ElevenWeilFarWeights.upper_13543530 valid_14354340

private def tail_12822810 : List Bin := bin_12822810 :: tail_13543530
private theorem valid_12822810 : Valid (primeWeight b15Width) 12822810 tail_12822810 :=
  valid_step (b := bin_12822810) (by decide) (by decide) ElevenWeilFarWeights.upper_12822810 valid_13543530

private def tail_12102090 : List Bin := bin_12102090 :: tail_12822810
private theorem valid_12102090 : Valid (primeWeight b15Width) 12102090 tail_12102090 :=
  valid_step (b := bin_12102090) (by decide) (by decide) ElevenWeilFarWeights.upper_12102090 valid_12822810

private def tail_11471460 : List Bin := bin_11471460 :: tail_12102090
private theorem valid_11471460 : Valid (primeWeight b15Width) 11471460 tail_11471460 :=
  valid_step (b := bin_11471460) (by decide) (by decide) ElevenWeilFarWeights.upper_11471460 valid_12102090

private def tail_10840830 : List Bin := bin_10840830 :: tail_11471460
private theorem valid_10840830 : Valid (primeWeight b15Width) 10840830 tail_10840830 :=
  valid_step (b := bin_10840830) (by decide) (by decide) ElevenWeilFarWeights.upper_10840830 valid_11471460

private def tail_10270260 : List Bin := bin_10270260 :: tail_10840830
private theorem valid_10270260 : Valid (primeWeight b15Width) 10270260 tail_10270260 :=
  valid_step (b := bin_10270260) (by decide) (by decide) ElevenWeilFarWeights.upper_10270260 valid_10840830

private def tail_9729720 : List Bin := bin_9729720 :: tail_10270260
private theorem valid_9729720 : Valid (primeWeight b15Width) 9729720 tail_9729720 :=
  valid_step (b := bin_9729720) (by decide) (by decide) ElevenWeilFarWeights.upper_9729720 valid_10270260

private def tail_9189180 : List Bin := bin_9189180 :: tail_9729720
private theorem valid_9189180 : Valid (primeWeight b15Width) 9189180 tail_9189180 :=
  valid_step (b := bin_9189180) (by decide) (by decide) ElevenWeilFarWeights.upper_9189180 valid_9729720

private def tail_8708700 : List Bin := bin_8708700 :: tail_9189180
private theorem valid_8708700 : Valid (primeWeight b15Width) 8708700 tail_8708700 :=
  valid_step (b := bin_8708700) (by decide) (by decide) ElevenWeilFarWeights.upper_8708700 valid_9189180

private def tail_8258250 : List Bin := bin_8258250 :: tail_8708700
private theorem valid_8258250 : Valid (primeWeight b15Width) 8258250 tail_8258250 :=
  valid_step (b := bin_8258250) (by decide) (by decide) ElevenWeilFarWeights.upper_8258250 valid_8708700

private def tail_7807800 : List Bin := bin_7807800 :: tail_8258250
private theorem valid_7807800 : Valid (primeWeight b15Width) 7807800 tail_7807800 :=
  valid_step (b := bin_7807800) (by decide) (by decide) ElevenWeilFarWeights.upper_7807800 valid_8258250

private def tail_7387380 : List Bin := bin_7387380 :: tail_7807800
private theorem valid_7387380 : Valid (primeWeight b15Width) 7387380 tail_7387380 :=
  valid_step (b := bin_7387380) (by decide) (by decide) ElevenWeilFarWeights.upper_7387380 valid_7807800

private def tail_7027020 : List Bin := bin_7027020 :: tail_7387380
private theorem valid_7027020 : Valid (primeWeight b15Width) 7027020 tail_7027020 :=
  valid_step (b := bin_7027020) (by decide) (by decide) ElevenWeilFarWeights.upper_7027020 valid_7387380

private def tail_6666660 : List Bin := bin_6666660 :: tail_7027020
private theorem valid_6666660 : Valid (primeWeight b15Width) 6666660 tail_6666660 :=
  valid_step (b := bin_6666660) (by decide) (by decide) ElevenWeilFarWeights.upper_6666660 valid_7027020

private def tail_6306300 : List Bin := bin_6306300 :: tail_6666660
private theorem valid_6306300 : Valid (primeWeight b15Width) 6306300 tail_6306300 :=
  valid_step (b := bin_6306300) (by decide) (by decide) ElevenWeilFarWeights.upper_6306300 valid_6666660

private def tail_5975970 : List Bin := bin_5975970 :: tail_6306300
private theorem valid_5975970 : Valid (primeWeight b15Width) 5975970 tail_5975970 :=
  valid_step (b := bin_5975970) (by decide) (by decide) ElevenWeilFarWeights.upper_5975970 valid_6306300

private def tail_5705700 : List Bin := bin_5705700 :: tail_5975970
private theorem valid_5705700 : Valid (primeWeight b15Width) 5705700 tail_5705700 :=
  valid_step (b := bin_5705700) (by decide) (by decide) ElevenWeilFarWeights.upper_5705700 valid_5975970

private def tail_5435430 : List Bin := bin_5435430 :: tail_5705700
private theorem valid_5435430 : Valid (primeWeight b15Width) 5435430 tail_5435430 :=
  valid_step (b := bin_5435430) (by decide) (by decide) ElevenWeilFarWeights.upper_5435430 valid_5705700

private def tail_5165160 : List Bin := bin_5165160 :: tail_5435430
private theorem valid_5165160 : Valid (primeWeight b15Width) 5165160 tail_5165160 :=
  valid_step (b := bin_5165160) (by decide) (by decide) ElevenWeilFarWeights.upper_5165160 valid_5435430

private def tail_4894890 : List Bin := bin_4894890 :: tail_5165160
private theorem valid_4894890 : Valid (primeWeight b15Width) 4894890 tail_4894890 :=
  valid_step (b := bin_4894890) (by decide) (by decide) ElevenWeilFarWeights.upper_4894890 valid_5165160

private def tail_4714710 : List Bin := bin_4714710 :: tail_4894890
private theorem valid_4714710 : Valid (primeWeight b15Width) 4714710 tail_4714710 :=
  valid_step (b := bin_4714710) (by decide) (by decide) ElevenWeilFarWeights.upper_4714710 valid_4894890

private def tail_4534530 : List Bin := bin_4534530 :: tail_4714710
private theorem valid_4534530 : Valid (primeWeight b15Width) 4534530 tail_4534530 :=
  valid_step (b := bin_4534530) (by decide) (by decide) ElevenWeilFarWeights.upper_4534530 valid_4714710

private def tail_4354350 : List Bin := bin_4354350 :: tail_4534530
private theorem valid_4354350 : Valid (primeWeight b15Width) 4354350 tail_4354350 :=
  valid_step (b := bin_4354350) (by decide) (by decide) ElevenWeilFarWeights.upper_4354350 valid_4534530

private def tail_4174170 : List Bin := bin_4174170 :: tail_4354350
private theorem valid_4174170 : Valid (primeWeight b15Width) 4174170 tail_4174170 :=
  valid_step (b := bin_4174170) (by decide) (by decide) ElevenWeilFarWeights.upper_4174170 valid_4354350

private def tail_4000000 : List Bin := bin_4000000 :: tail_4174170
private theorem valid_4000000 : Valid (primeWeight b15Width) 4000000 tail_4000000 :=
  valid_step (b := bin_4000000) (by decide) (by decide) ElevenWeilWeightSamples.bounds_4000000.2 valid_4174170

private theorem prefixes_checked :
    (4000000 :: (tail_4000000).map Bin.hi).all
      (fun n => decide (n % 30030 = 0 ∨ n % 30030 = 6010 ∨ n % 30030 = 11739)) = true := by
  decide +kernel

private theorem price : costAux 4000000 fastPrefix tail_4000000 = (196499803599205673/100000000000000000) := by decide +kernel

/-- For every ordinary sign character the signed loss of the entire tail above four
million is at most the sum of the certified degree-one and proper-power charges. -/
theorem far_loss_le (χ : ClassGroup (𝓞 ElevenSelmerField) →* ℤˣ) :
    -signedTail 58952625459 (primeWeight b15Width) 4000000 χ ≤
      ((991521525294578799/500000000000000000) : ℝ) := by
  have h := far_signedTail_le (X := 58952625459) (A := 4000000)
    (by decide) (by decide) (primeWeight b15Width) χ fastPrefix tail_4000000
    (by decide) valid_4000000
    (fun n hn => fastPrefix_eq (of_decide_eq_true (List.all_eq_true.mp prefixes_checked n hn)))
    ((4511253649275217/250000000000000000) : ℝ)
    (fun t ht hn => ElevenWeilLatePowerData.composite_loss_le t ht hn χ)
  rw [price] at h
  exact h.trans_eq (by norm_num)

end Proofs.Beal.ElevenWeilFarWheelData
