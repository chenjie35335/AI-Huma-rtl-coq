From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobStep HumaDutWbRobKeep HumaDutWbRobEdge.
Module WbRobLanes.
Import WbRobMask WbRobRest.
Record load := Load { pulse:link; address:link; base:nat }.
Definition lanes := [
  Load (L 57536 513 33) (L 282583 502 550) 1353;
  Load (L 57547 513 31) (L 282557 502 535) 1214;
  Load (L 57558 513 29) (L 282531 502 520) 1075;
  Load (L 57569 513 27) (L 282507 502 505) 936].
Definition select_load u :=
  let m:=id (filter_bits u) in
  nth (if m =? 89699 then 0 else if m =? 89713 then 1 else if m =? 89727 then 2 else 3)
    lanes (hd (Load (L 0 0 0) (L 0 0 0) 0) lanes).
Definition cmp n u :=
  let i := (base (select_load u) + 16*(n mod 8) + n/8)%nat in
  let k := id (change_en u)-1 in
  if Nat.ltb i 1035 then L k 502 i else L k 503 (i-1035).
Definition expr n l :=
  if Nat.eqb n 0 then VExprUniOp VUniNot (op (address l))
  else test (op (address l)) (RV.lit 7 (Z.of_nat n)).
Definition high_masks := [89756;89770;89784;89798;89812;89826;89839;89853].
Definition checked f n u :=
  if id (filter_bits u) <? 89756 then
    let l := select_load u in
    eqn_at f (cmp n u) 1 (expr n l) /\
    eqn_at f (change_en u) 1 (la (op (pulse l)) (op (cmp n u)))
  else existsb (Z.eqb (id (filter_bits u))) high_masks = true.
Fixpoint group f n us := match us with
  | [] => True | u::vs => checked f n u /\ group f n vs end.
Fixpoint all f n ts := match ts with
  | [] => True | t::vs => group f n (suffix t) /\ all f (S n) vs end.
Lemma restore ps n ts : all (cache ps) n ts -> all (row_at cells) n ts.
Proof.
  revert n. induction ts as [|t ts IH];intro n;[auto|]. intros [A B].
  split;[|exact (IH (S n) B)]. clear B IH. induction (suffix t) as [|u us IH];[auto|].
  destruct A as [A B]. split;[|exact (IH B)]. unfold checked,eqn_at in *.
  destruct (id (filter_bits u) <? 89756);[rewrite !cache_ok in A|];exact A.
Qed.
Lemma at_n n xs i t :
  all (row_at cells) n xs -> nth_error xs i=Some t ->
  forall u, In u (suffix t) -> checked (row_at cells) (n+i) u.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r. destruct A as [A _].
    clear IH. induction (suffix t) as [|u us IH];[contradiction|].
    intros v [<-|Q];[exact (proj1 A)|exact (IH (proj2 A) _ Q)].
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
End WbRobLanes.
