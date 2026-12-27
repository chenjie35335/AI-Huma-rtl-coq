From Coq Require Import ZArith.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead.
Import Stq StqRead StqLanes.
Local Open Scope Z_scope.
Definition channel0 := Channel
  (Pin 57950 217 42) (Pin 174730 218 384) (Pin 174731 224 7) (Pin 174732 224 8)
  (Pin 364122 0 1800) (Pin 174734 247 172) (Pin 364123 0 1801).
Lemma channel0_ok : cert channel0 lane0.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel1 := Channel
  (Pin 57966 217 43) (Pin 174772 218 785) (Pin 174773 227 7) (Pin 174775 227 8)
  (Pin 364124 0 1802) (Pin 174776 247 195) (Pin 364125 0 1803).
Lemma channel1_ok : cert channel1 lane1.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel2 := Channel
  (Pin 57983 217 44) (Pin 174815 219 169) (Pin 174817 230 7) (Pin 174818 230 8)
  (Pin 364126 0 1804) (Pin 174819 247 218) (Pin 364127 0 1805).
Lemma channel2_ok : cert channel2 lane2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel3 := Channel
  (Pin 57999 217 45) (Pin 174855 219 574) (Pin 174856 233 7) (Pin 174857 233 8)
  (Pin 364128 0 1806) (Pin 174858 247 241) (Pin 364129 0 1807).
Lemma channel3_ok : cert channel3 lane3.
Proof. vm_compute. repeat constructor;discriminate. Qed.
