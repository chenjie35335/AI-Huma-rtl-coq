From Coq Require Import List ZArith Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutResultGraph
  HumaDutResultCommon HumaDutWbSelect.
From Huma Require Import HumaDutResultRow1 HumaDutResultRow2 HumaDutResultRow3 HumaDutResultRow4.
From Huma Require Import HumaDutResultRow5 HumaDutResultRow6 HumaDutResultRow7 HumaDutResultRow8.
From Huma Require Import HumaDutResultRow9 HumaDutResultRow10 HumaDutResultRow11 HumaDutResultRow12.
From Huma Require Import HumaDutResultRow13 HumaDutResultRow14 HumaDutResultRow15 HumaDutResultRow16.
From Huma Require Import HumaDutResultRow17 HumaDutResultRow18 HumaDutResultRow19 HumaDutResultRow20.
From Huma Require Import HumaDutResultRow21 HumaDutResultRow22 HumaDutResultRow23 HumaDutResultRow24.
From Huma Require Import HumaDutResultRow25 HumaDutResultRow26 HumaDutResultRow27 HumaDutResultRow28.
From Huma Require Import HumaDutResultRow29 HumaDutResultRow30 HumaDutResultRow31.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Module RefBank.
Lemma certificate i : 0<i<32 ->
  exists gate ls, Graph.verified i gate program ls.
Proof.
  intro R. replace i with (Z.of_nat (Z.to_nat i)) by lia.
  assert (N : (0 < Z.to_nat i < 32)%nat) by lia.
  revert N. generalize (Z.to_nat i). intro n. destruct n;[lia|].
  destruct n;[intros;do 2 eexists;exact row1|].
  destruct n;[intros;do 2 eexists;exact row2|].
  destruct n;[intros;do 2 eexists;exact row3|].
  destruct n;[intros;do 2 eexists;exact row4|].
  destruct n;[intros;do 2 eexists;exact row5|].
  destruct n;[intros;do 2 eexists;exact row6|].
  destruct n;[intros;do 2 eexists;exact row7|].
  destruct n;[intros;do 2 eexists;exact row8|].
  destruct n;[intros;do 2 eexists;exact row9|].
  destruct n;[intros;do 2 eexists;exact row10|].
  destruct n;[intros;do 2 eexists;exact row11|].
  destruct n;[intros;do 2 eexists;exact row12|].
  destruct n;[intros;do 2 eexists;exact row13|].
  destruct n;[intros;do 2 eexists;exact row14|].
  destruct n;[intros;do 2 eexists;exact row15|].
  destruct n;[intros;do 2 eexists;exact row16|].
  destruct n;[intros;do 2 eexists;exact row17|].
  destruct n;[intros;do 2 eexists;exact row18|].
  destruct n;[intros;do 2 eexists;exact row19|].
  destruct n;[intros;do 2 eexists;exact row20|].
  destruct n;[intros;do 2 eexists;exact row21|].
  destruct n;[intros;do 2 eexists;exact row22|].
  destruct n;[intros;do 2 eexists;exact row23|].
  destruct n;[intros;do 2 eexists;exact row24|].
  destruct n;[intros;do 2 eexists;exact row25|].
  destruct n;[intros;do 2 eexists;exact row26|].
  destruct n;[intros;do 2 eexists;exact row27|].
  destruct n;[intros;do 2 eexists;exact row28|].
  destruct n;[intros;do 2 eexists;exact row29|].
  destruct n;[intros;do 2 eexists;exact row30|].
  destruct n;[intros;do 2 eexists;exact row31|].
  lia.
Qed.
Theorem on_trace start env snapshots k i y :
  DutTrace.legal start env snapshots k ->
  let st := fst (snapshots k) in
  DutTrace.signal st 100712 5 i -> DutTrace.signal st 99998 63 y ->
  i <> 0 -> DutTrace.signal st (WbSelect.next_id i) 32 (y mod 2^32).
Proof.
  intros L st A Y N. pose proof (proj1 A) as R. change (0 <= i < 32) in R.
  destruct (certificate i ltac:(lia)) as [gate [ls C]].
  destruct (Frame.at_edge _ _ _ _ L) as [d H].
  exact (Graph.bank d st H i gate ltac:(lia) (proj1 C) program ls
    (proj1 program_checked) (proj2 program_checked) C y A Y).
Qed.
End RefBank.
Print Assumptions RefBank.on_trace.
