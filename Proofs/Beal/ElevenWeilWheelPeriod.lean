module

public import Proofs.Beal.ElevenWeilTailWheel

/-! # The period and endpoint remainders of the signed prime-counting wheel

The generator is `attempts/beal/c3/codex/b12/far_wheel_bins.py period`.
Each kernel check covers at most 256 integers.
-/

@[expose] public section

namespace Proofs.Beal.ElevenWeilWheelPeriod

open Finset ElevenWeilTailWheel

set_option Elab.async false
set_option maxRecDepth 4000

private abbrev wheelInitial := initial wheelModulus (degreeOneCost true)

private def chunk (a n : ℕ) : ℕ :=
  ∑ i ∈ range n, degreeOneCost true ((a + i + 1) % wheelModulus)

private theorem advance {a n v t : ℕ} (h : wheelInitial a = v) (hc : chunk a n = t) :
    wheelInitial (a + n) = v + t := by
  unfold wheelInitial initial
  rw [sum_range_add]
  change wheelInitial a + chunk a n = _
  rw [h, hc]

private theorem prefix_0 : wheelInitial 0 = 0 := by simp [wheelInitial, initial]

private theorem prefix_256 : wheelInitial 256 = 80 :=
  advance (n := 256) (t := 80) prefix_0 (by decide +kernel)

private theorem prefix_512 : wheelInitial 512 = 150 :=
  advance (n := 256) (t := 70) prefix_256 (by decide +kernel)

private theorem prefix_768 : wheelInitial 768 = 235 :=
  advance (n := 256) (t := 85) prefix_512 (by decide +kernel)

private theorem prefix_1024 : wheelInitial 1024 = 315 :=
  advance (n := 256) (t := 80) prefix_768 (by decide +kernel)

private theorem prefix_1280 : wheelInitial 1280 = 370 :=
  advance (n := 256) (t := 55) prefix_1024 (by decide +kernel)

private theorem prefix_1536 : wheelInitial 1536 = 445 :=
  advance (n := 256) (t := 75) prefix_1280 (by decide +kernel)

private theorem prefix_1792 : wheelInitial 1792 = 505 :=
  advance (n := 256) (t := 60) prefix_1536 (by decide +kernel)

private theorem prefix_2048 : wheelInitial 2048 = 570 :=
  advance (n := 256) (t := 65) prefix_1792 (by decide +kernel)

private theorem prefix_2304 : wheelInitial 2304 = 650 :=
  advance (n := 256) (t := 80) prefix_2048 (by decide +kernel)

private theorem prefix_2560 : wheelInitial 2560 = 740 :=
  advance (n := 256) (t := 90) prefix_2304 (by decide +kernel)

private theorem prefix_2816 : wheelInitial 2816 = 810 :=
  advance (n := 256) (t := 70) prefix_2560 (by decide +kernel)

private theorem prefix_3072 : wheelInitial 3072 = 895 :=
  advance (n := 256) (t := 85) prefix_2816 (by decide +kernel)

private theorem prefix_3328 : wheelInitial 3328 = 970 :=
  advance (n := 256) (t := 75) prefix_3072 (by decide +kernel)

private theorem prefix_3584 : wheelInitial 3584 = 1020 :=
  advance (n := 256) (t := 50) prefix_3328 (by decide +kernel)

private theorem prefix_3840 : wheelInitial 3840 = 1095 :=
  advance (n := 256) (t := 75) prefix_3584 (by decide +kernel)

private theorem prefix_4096 : wheelInitial 4096 = 1180 :=
  advance (n := 256) (t := 85) prefix_3840 (by decide +kernel)

private theorem prefix_4352 : wheelInitial 4352 = 1245 :=
  advance (n := 256) (t := 65) prefix_4096 (by decide +kernel)

private theorem prefix_4608 : wheelInitial 4608 = 1315 :=
  advance (n := 256) (t := 70) prefix_4352 (by decide +kernel)

private theorem prefix_4864 : wheelInitial 4864 = 1415 :=
  advance (n := 256) (t := 100) prefix_4608 (by decide +kernel)

private theorem prefix_5120 : wheelInitial 5120 = 1475 :=
  advance (n := 256) (t := 60) prefix_4864 (by decide +kernel)

private theorem prefix_5376 : wheelInitial 5376 = 1555 :=
  advance (n := 256) (t := 80) prefix_5120 (by decide +kernel)

private theorem prefix_5632 : wheelInitial 5632 = 1640 :=
  advance (n := 256) (t := 85) prefix_5376 (by decide +kernel)

private theorem prefix_5888 : wheelInitial 5888 = 1700 :=
  advance (n := 256) (t := 60) prefix_5632 (by decide +kernel)

private theorem prefix_6010 : wheelInitial 6010 = 1730 :=
  advance (n := 122) (t := 30) prefix_5888 (by decide +kernel)

private theorem prefix_6144 : wheelInitial 6144 = 1750 :=
  advance (n := 134) (t := 20) prefix_6010 (by decide +kernel)

private theorem prefix_6400 : wheelInitial 6400 = 1815 :=
  advance (n := 256) (t := 65) prefix_6144 (by decide +kernel)

private theorem prefix_6656 : wheelInitial 6656 = 1900 :=
  advance (n := 256) (t := 85) prefix_6400 (by decide +kernel)

private theorem prefix_6912 : wheelInitial 6912 = 1980 :=
  advance (n := 256) (t := 80) prefix_6656 (by decide +kernel)

private theorem prefix_7168 : wheelInitial 7168 = 2060 :=
  advance (n := 256) (t := 80) prefix_6912 (by decide +kernel)

private theorem prefix_7424 : wheelInitial 7424 = 2145 :=
  advance (n := 256) (t := 85) prefix_7168 (by decide +kernel)

private theorem prefix_7680 : wheelInitial 7680 = 2210 :=
  advance (n := 256) (t := 65) prefix_7424 (by decide +kernel)

private theorem prefix_7936 : wheelInitial 7936 = 2290 :=
  advance (n := 256) (t := 80) prefix_7680 (by decide +kernel)

private theorem prefix_8192 : wheelInitial 8192 = 2345 :=
  advance (n := 256) (t := 55) prefix_7936 (by decide +kernel)

private theorem prefix_8448 : wheelInitial 8448 = 2420 :=
  advance (n := 256) (t := 75) prefix_8192 (by decide +kernel)

private theorem prefix_8704 : wheelInitial 8704 = 2490 :=
  advance (n := 256) (t := 70) prefix_8448 (by decide +kernel)

private theorem prefix_8960 : wheelInitial 8960 = 2560 :=
  advance (n := 256) (t := 70) prefix_8704 (by decide +kernel)

private theorem prefix_9216 : wheelInitial 9216 = 2640 :=
  advance (n := 256) (t := 80) prefix_8960 (by decide +kernel)

private theorem prefix_9472 : wheelInitial 9472 = 2725 :=
  advance (n := 256) (t := 85) prefix_9216 (by decide +kernel)

private theorem prefix_9728 : wheelInitial 9728 = 2800 :=
  advance (n := 256) (t := 75) prefix_9472 (by decide +kernel)

private theorem prefix_9984 : wheelInitial 9984 = 2885 :=
  advance (n := 256) (t := 85) prefix_9728 (by decide +kernel)

private theorem prefix_10240 : wheelInitial 10240 = 2955 :=
  advance (n := 256) (t := 70) prefix_9984 (by decide +kernel)

private theorem prefix_10496 : wheelInitial 10496 = 3000 :=
  advance (n := 256) (t := 45) prefix_10240 (by decide +kernel)

private theorem prefix_10752 : wheelInitial 10752 = 3070 :=
  advance (n := 256) (t := 70) prefix_10496 (by decide +kernel)

private theorem prefix_11008 : wheelInitial 11008 = 3140 :=
  advance (n := 256) (t := 70) prefix_10752 (by decide +kernel)

private theorem prefix_11264 : wheelInitial 11264 = 3215 :=
  advance (n := 256) (t := 75) prefix_11008 (by decide +kernel)

private theorem prefix_11520 : wheelInitial 11520 = 3295 :=
  advance (n := 256) (t := 80) prefix_11264 (by decide +kernel)

private theorem prefix_11739 : wheelInitial 11739 = 3360 :=
  advance (n := 219) (t := 65) prefix_11520 (by decide +kernel)

private theorem prefix_11776 : wheelInitial 11776 = 3385 :=
  advance (n := 37) (t := 25) prefix_11739 (by decide +kernel)

private theorem prefix_12032 : wheelInitial 12032 = 3450 :=
  advance (n := 256) (t := 65) prefix_11776 (by decide +kernel)

private theorem prefix_12288 : wheelInitial 12288 = 3525 :=
  advance (n := 256) (t := 75) prefix_12032 (by decide +kernel)

private theorem prefix_12544 : wheelInitial 12544 = 3610 :=
  advance (n := 256) (t := 85) prefix_12288 (by decide +kernel)

private theorem prefix_12800 : wheelInitial 12800 = 3670 :=
  advance (n := 256) (t := 60) prefix_12544 (by decide +kernel)

private theorem prefix_13056 : wheelInitial 13056 = 3745 :=
  advance (n := 256) (t := 75) prefix_12800 (by decide +kernel)

private theorem prefix_13312 : wheelInitial 13312 = 3805 :=
  advance (n := 256) (t := 60) prefix_13056 (by decide +kernel)

private theorem prefix_13568 : wheelInitial 13568 = 3885 :=
  advance (n := 256) (t := 80) prefix_13312 (by decide +kernel)

private theorem prefix_13824 : wheelInitial 13824 = 3955 :=
  advance (n := 256) (t := 70) prefix_13568 (by decide +kernel)

private theorem prefix_14080 : wheelInitial 14080 = 4025 :=
  advance (n := 256) (t := 70) prefix_13824 (by decide +kernel)

private theorem prefix_14336 : wheelInitial 14336 = 4125 :=
  advance (n := 256) (t := 100) prefix_14080 (by decide +kernel)

private theorem prefix_14592 : wheelInitial 14592 = 4195 :=
  advance (n := 256) (t := 70) prefix_14336 (by decide +kernel)

private theorem prefix_14848 : wheelInitial 14848 = 4255 :=
  advance (n := 256) (t := 60) prefix_14592 (by decide +kernel)

private theorem prefix_15104 : wheelInitial 15104 = 4335 :=
  advance (n := 256) (t := 80) prefix_14848 (by decide +kernel)

private theorem prefix_15360 : wheelInitial 15360 = 4405 :=
  advance (n := 256) (t := 70) prefix_15104 (by decide +kernel)

private theorem prefix_15616 : wheelInitial 15616 = 4470 :=
  advance (n := 256) (t := 65) prefix_15360 (by decide +kernel)

private theorem prefix_15872 : wheelInitial 15872 = 4560 :=
  advance (n := 256) (t := 90) prefix_15616 (by decide +kernel)

private theorem prefix_16128 : wheelInitial 16128 = 4625 :=
  advance (n := 256) (t := 65) prefix_15872 (by decide +kernel)

private theorem prefix_16384 : wheelInitial 16384 = 4690 :=
  advance (n := 256) (t := 65) prefix_16128 (by decide +kernel)

private theorem prefix_16640 : wheelInitial 16640 = 4785 :=
  advance (n := 256) (t := 95) prefix_16384 (by decide +kernel)

private theorem prefix_16896 : wheelInitial 16896 = 4865 :=
  advance (n := 256) (t := 80) prefix_16640 (by decide +kernel)

private theorem prefix_17152 : wheelInitial 17152 = 4930 :=
  advance (n := 256) (t := 65) prefix_16896 (by decide +kernel)

private theorem prefix_17408 : wheelInitial 17408 = 5010 :=
  advance (n := 256) (t := 80) prefix_17152 (by decide +kernel)

private theorem prefix_17664 : wheelInitial 17664 = 5085 :=
  advance (n := 256) (t := 75) prefix_17408 (by decide +kernel)

private theorem prefix_17920 : wheelInitial 17920 = 5150 :=
  advance (n := 256) (t := 65) prefix_17664 (by decide +kernel)

private theorem prefix_18176 : wheelInitial 18176 = 5230 :=
  advance (n := 256) (t := 80) prefix_17920 (by decide +kernel)

private theorem prefix_18432 : wheelInitial 18432 = 5300 :=
  advance (n := 256) (t := 70) prefix_18176 (by decide +kernel)

private theorem prefix_18688 : wheelInitial 18688 = 5380 :=
  advance (n := 256) (t := 80) prefix_18432 (by decide +kernel)

private theorem prefix_18944 : wheelInitial 18944 = 5450 :=
  advance (n := 256) (t := 70) prefix_18688 (by decide +kernel)

private theorem prefix_19200 : wheelInitial 19200 = 5525 :=
  advance (n := 256) (t := 75) prefix_18944 (by decide +kernel)

private theorem prefix_19456 : wheelInitial 19456 = 5595 :=
  advance (n := 256) (t := 70) prefix_19200 (by decide +kernel)

private theorem prefix_19712 : wheelInitial 19712 = 5665 :=
  advance (n := 256) (t := 70) prefix_19456 (by decide +kernel)

private theorem prefix_19968 : wheelInitial 19968 = 5735 :=
  advance (n := 256) (t := 70) prefix_19712 (by decide +kernel)

private theorem prefix_20224 : wheelInitial 20224 = 5805 :=
  advance (n := 256) (t := 70) prefix_19968 (by decide +kernel)

private theorem prefix_20480 : wheelInitial 20480 = 5875 :=
  advance (n := 256) (t := 70) prefix_20224 (by decide +kernel)

private theorem prefix_20736 : wheelInitial 20736 = 5950 :=
  advance (n := 256) (t := 75) prefix_20480 (by decide +kernel)

private theorem prefix_20992 : wheelInitial 20992 = 6025 :=
  advance (n := 256) (t := 75) prefix_20736 (by decide +kernel)

private theorem prefix_21248 : wheelInitial 21248 = 6100 :=
  advance (n := 256) (t := 75) prefix_20992 (by decide +kernel)

private theorem prefix_21504 : wheelInitial 21504 = 6200 :=
  advance (n := 256) (t := 100) prefix_21248 (by decide +kernel)

private theorem prefix_21760 : wheelInitial 21760 = 6255 :=
  advance (n := 256) (t := 55) prefix_21504 (by decide +kernel)

private theorem prefix_22016 : wheelInitial 22016 = 6320 :=
  advance (n := 256) (t := 65) prefix_21760 (by decide +kernel)

private theorem prefix_22272 : wheelInitial 22272 = 6400 :=
  advance (n := 256) (t := 80) prefix_22016 (by decide +kernel)

private theorem prefix_22528 : wheelInitial 22528 = 6460 :=
  advance (n := 256) (t := 60) prefix_22272 (by decide +kernel)

private theorem prefix_22784 : wheelInitial 22784 = 6545 :=
  advance (n := 256) (t := 85) prefix_22528 (by decide +kernel)

private theorem prefix_23040 : wheelInitial 23040 = 6625 :=
  advance (n := 256) (t := 80) prefix_22784 (by decide +kernel)

private theorem prefix_23296 : wheelInitial 23296 = 6665 :=
  advance (n := 256) (t := 40) prefix_23040 (by decide +kernel)

private theorem prefix_23552 : wheelInitial 23552 = 6755 :=
  advance (n := 256) (t := 90) prefix_23296 (by decide +kernel)

private theorem prefix_23808 : wheelInitial 23808 = 6850 :=
  advance (n := 256) (t := 95) prefix_23552 (by decide +kernel)

private theorem prefix_24064 : wheelInitial 24064 = 6910 :=
  advance (n := 256) (t := 60) prefix_23808 (by decide +kernel)

private theorem prefix_24320 : wheelInitial 24320 = 6975 :=
  advance (n := 256) (t := 65) prefix_24064 (by decide +kernel)

private theorem prefix_24576 : wheelInitial 24576 = 7065 :=
  advance (n := 256) (t := 90) prefix_24320 (by decide +kernel)

private theorem prefix_24832 : wheelInitial 24832 = 7125 :=
  advance (n := 256) (t := 60) prefix_24576 (by decide +kernel)

private theorem prefix_25088 : wheelInitial 25088 = 7210 :=
  advance (n := 256) (t := 85) prefix_24832 (by decide +kernel)

private theorem prefix_25344 : wheelInitial 25344 = 7285 :=
  advance (n := 256) (t := 75) prefix_25088 (by decide +kernel)

private theorem prefix_25600 : wheelInitial 25600 = 7350 :=
  advance (n := 256) (t := 65) prefix_25344 (by decide +kernel)

private theorem prefix_25856 : wheelInitial 25856 = 7440 :=
  advance (n := 256) (t := 90) prefix_25600 (by decide +kernel)

private theorem prefix_26112 : wheelInitial 26112 = 7520 :=
  advance (n := 256) (t := 80) prefix_25856 (by decide +kernel)

private theorem prefix_26368 : wheelInitial 26368 = 7590 :=
  advance (n := 256) (t := 70) prefix_26112 (by decide +kernel)

private theorem prefix_26624 : wheelInitial 26624 = 7650 :=
  advance (n := 256) (t := 60) prefix_26368 (by decide +kernel)

private theorem prefix_26880 : wheelInitial 26880 = 7735 :=
  advance (n := 256) (t := 85) prefix_26624 (by decide +kernel)

private theorem prefix_27136 : wheelInitial 27136 = 7800 :=
  advance (n := 256) (t := 65) prefix_26880 (by decide +kernel)

private theorem prefix_27392 : wheelInitial 27392 = 7890 :=
  advance (n := 256) (t := 90) prefix_27136 (by decide +kernel)

private theorem prefix_27648 : wheelInitial 27648 = 7950 :=
  advance (n := 256) (t := 60) prefix_27392 (by decide +kernel)

private theorem prefix_27904 : wheelInitial 27904 = 8020 :=
  advance (n := 256) (t := 70) prefix_27648 (by decide +kernel)

private theorem prefix_28160 : wheelInitial 28160 = 8105 :=
  advance (n := 256) (t := 85) prefix_27904 (by decide +kernel)

private theorem prefix_28416 : wheelInitial 28416 = 8190 :=
  advance (n := 256) (t := 85) prefix_28160 (by decide +kernel)

private theorem prefix_28672 : wheelInitial 28672 = 8260 :=
  advance (n := 256) (t := 70) prefix_28416 (by decide +kernel)

private theorem prefix_28928 : wheelInitial 28928 = 8330 :=
  advance (n := 256) (t := 70) prefix_28672 (by decide +kernel)

private theorem prefix_29184 : wheelInitial 29184 = 8400 :=
  advance (n := 256) (t := 70) prefix_28928 (by decide +kernel)

private theorem prefix_29440 : wheelInitial 29440 = 8460 :=
  advance (n := 256) (t := 60) prefix_29184 (by decide +kernel)

private theorem prefix_29696 : wheelInitial 29696 = 8545 :=
  advance (n := 256) (t := 85) prefix_29440 (by decide +kernel)

private theorem prefix_29952 : wheelInitial 29952 = 8620 :=
  advance (n := 256) (t := 75) prefix_29696 (by decide +kernel)

private theorem prefix_30030 : wheelInitial 30030 = 8640 :=
  advance (n := 78) (t := 20) prefix_29952 (by decide +kernel)

/-- Prefix at the aligned wheel endpoints and at the two exceptional remainders. -/
def fastPrefix (n : ℕ) : ℕ := n / 30030 * 8640 +
  (if n % 30030 = 6010 then 1730 else if n % 30030 = 11739 then 3360 else 0)

theorem fastPrefix_eq {n : ℕ}
    (h : n % 30030 = 0 ∨ n % 30030 = 6010 ∨ n % 30030 = 11739) :
    fastPrefix n = wheelPrefix wheelModulus (degreeOneCost true) n := by
  change _ = n / 30030 * wheelInitial 30030 + wheelInitial (n % 30030)
  rw [prefix_30030]
  rcases h with h | h | h <;> simp [fastPrefix, h, prefix_0, prefix_6010, prefix_11739]

end Proofs.Beal.ElevenWeilWheelPeriod
