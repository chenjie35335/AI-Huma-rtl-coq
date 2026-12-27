From Coq Require Import List.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMatch.
Import StqDataRows StqDataMatch.
Lemma checked_port1 : tested 1 src1 hit1 (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
