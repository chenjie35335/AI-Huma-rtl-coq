From Coq Require Import ZArith.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqRead.
Import Stq StqRead StqLanes.
Local Open Scope Z_scope.
Definition channel4 := Channel
  (Pin 58015 217 46) (Pin 174897 219 981) (Pin 174898 236 7) (Pin 174899 236 8)
  (Pin 364130 0 1808) (Pin 174900 247 264) (Pin 364131 0 1809).
Lemma channel4_ok : cert channel4 lane4.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel5 := Channel
  (Pin 58031 217 47) (Pin 174934 220 404) (Pin 174935 239 7) (Pin 174936 239 8)
  (Pin 364132 0 1810) (Pin 174937 247 287) (Pin 364133 0 1811).
Lemma channel5_ok : cert channel5 lane5.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel6 := Channel
  (Pin 58047 217 48) (Pin 174970 220 815) (Pin 174971 242 7) (Pin 174972 242 8)
  (Pin 364134 0 1812) (Pin 174973 247 310) (Pin 364135 0 1813).
Lemma channel6_ok : cert channel6 lane6.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition channel7 := Channel
  (Pin 58063 217 49) (Pin 175010 221 252) (Pin 175011 245 7) (Pin 175012 245 8)
  (Pin 364136 0 1814) (Pin 175013 247 333) (Pin 364137 0 1815).
Lemma channel7_ok : cert channel7 lane7.
Proof. vm_compute. repeat constructor;discriminate. Qed.
