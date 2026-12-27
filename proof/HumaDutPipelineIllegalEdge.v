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
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.
From Huma Require Import HumaDutPipelineIllegalCheck HumaDutPipelineIllegalStep.
Module PipelineIllegalEdge.
Import PipelineIllegalCheck.
Definition pin n :=
 let k:=key n in
 if k <? 257568 then L k 863 (Z.to_nat (k-256082))
 else if k <? 259059 then L k 864 (Z.to_nat (k-257568))
 else L k 865 (Z.to_nat (k-259059)).
Definition fragment t := ReadZero.t (gated t) 146 12.
Definition connections (f:lookup_fn) n t :=
 let l:=pin n in
 f (ReadZero.page l) (idx l) = Some (RV.Eqn (id l) 1 true None
    (RV.resize 1 (tap_expr 1 (fragment t)))).
Fixpoint rows f n ts :=
  match ts with [] => True | t::us => connections f n t /\ rows f (S n) us end.
Local Notation memo := (cache [863;864;865]%nat).
Lemma append n xs ys :
  rows memo n xs -> rows memo (n+List.length xs) ys -> rows memo n (xs ++ ys)%list.
Proof.
  revert n. induction xs as [|x xs IH];intros n A B.
  - rewrite Nat.add_0_r in B. exact B.
  - cbn [List.length] in B. rewrite Nat.add_succ_r in B. destruct A as [C D].
    exact (conj C (IH (S n) D B)).
Qed.
Lemma checked : rows memo O WbRobEdge.tails.
Proof.
  unfold WbRobEdge.tails.
  do 7 (apply append; [vm_compute;do 16 (split;[repeat split;reflexivity|]);exact I|]).
  vm_compute;do 16 (split;[repeat split;reflexivity|]);exact I.
Qed.
Lemma at_n n xs i r :
  rows memo n xs -> nth_error xs i = Some r -> connections (row_at cells) (n+i) r.
Proof.
  revert n i. induction xs as [|x xs IH];intros n [|i] A R;try discriminate.
  - injection R as ->. rewrite Nat.add_0_r.
    destruct A as [A _]. unfold connections in *. rewrite cache_ok in A. exact A.
  - rewrite Nat.add_succ_r. exact (IH (S n) i (proj2 A) R).
Qed.
Lemma pin_id n : id (pin n) = key n.
Proof. unfold pin. repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity. Qed.
Definition stored st n := word st (key n).
Definition incoming st n := StqWrite.cut (word st (id (fresh (WbRobEdge.entry n)))) 12 1.
Lemma capture start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  stored after n = 0 -> (if flag st PhysicalGuard.running then
    if WbRobEdge.replaced st n then incoming st n else stored st n else 0)=0.
Proof.
  intros L N st after.
  destruct (WbRobEdge.physical _ N) as (_ & _ & _ & B & W & D & S & F & M & R & _).
  pose proof (at_n O WbRobEdge.tails n _ checked (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N)) as C.
  rewrite Nat.add_0_l in C.
  set (t := WbRobEdge.entry n). fold t in B,W,S,F,M,R,D,C.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff 1 (tapped (pin n) 1) (fragment t)).
  { split;[reflexivity|]. split;[lia|]. split; [|exact C].
    split; [exact (width_of _ _ _ R)|cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Raw.
  assert (Cap : word after (id (pin n)) = StqWrite.cut (word st (id (gated t))) 12 1) by (exact Raw).
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ 12 7 _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) D) as Extract.
  change (StqWrite.cut (ArbBus.val st (packed t)) 12 7 = word st (id (last7 t))) in Extract.
  assert (Hold : StqWrite.cut (ArbBus.val st (packed t)) 12 1 = 0 -> word st (id (pin n))=0).
  { intro Zero. rewrite pin_id. apply (PipelineIllegalStep.retained d st H _ N). fold t. rewrite <- Extract.
    exact (eq_trans (MatchExtract.nested (ArbBus.val st (packed t)) 12 7 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) Zero). }
  pose proof (tap_bit d st H _ _ _ S) as Gate.

  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    Gate (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  unfold stored,incoming. fold t. rewrite <- pin_id,Cap,Enabled.
  change (StqWrite.cut (word st (id (gated t))) 12 1 = 0 -> (
    if b then if flag st (id (alloc t)) then
      StqWrite.cut (word st (id (fresh t))) 12 1
    else word st (id (pin n)) else 0)=0).
  unfold word at 1. rewrite Q. destruct b.
  - destruct (flag st (id (alloc t)));[auto|exact Hold].
  - auto.
Qed.
End PipelineIllegalEdge.
