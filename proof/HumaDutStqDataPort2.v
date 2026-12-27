From Coq Require Import List.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataMatch.
Import StqDataRows StqDataMatch.
Lemma checked_port2 : tested 2 src2 hit2 (seq 0 64).
Proof. vm_compute. do 64 (split;[repeat constructor|]). exact I. Qed.
