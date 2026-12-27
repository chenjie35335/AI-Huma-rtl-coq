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
From Huma Require Import HumaDutNpcDeepIqTagCert HumaDutStqWrite.
Module NpcDeepIqTagEdge.
Import WbRobMask WbRobRest WbRobRetained NpcDeepIqTagCert.
Definition stored st n a := word st (key n a).
Definition incoming st n a := StqWrite.cut (word st (id (fresh (WbRobEdge.entry n)))) (off a) (width a).
Lemma capture start env snapshots j n a :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  stored after n a = if flag st PhysicalGuard.running then
    if WbRobEdge.replaced st n then incoming st n a else stored st n a else 0.
Proof.
  intros L N st after.
  assert (Sz : 0 <= off a /\ 0 < width a /\ off a + width a <= 146) by
    (destruct a;cbn [width off];lia).
  destruct (WbRobEdge.physical _ N) as (_ & _ & _ & B & W & _ & S & F & M & R & _).
  pose proof (at_n O WbRobEdge.tails n _ a checked (nth_error_nth' WbRobEdge.tails WbRobEdge.dummy N)) as [D C].
  rewrite Nat.add_0_l in D,C.
  set (t := WbRobEdge.entry n). fold t in B,W,S,F,M,R,D,C.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff (width a) (tapped (pin n a) (width a)) (fragment t a)).
  { split;[reflexivity|]. split;[lia|]. split; [|destruct a;exact C].
    split; [exact (width_of _ _ _ R)|destruct a;cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Raw.
  assert (Cap : word after (id (pin n a)) = StqWrite.cut (word st (id (gated t))) (off a) (width a)) by (destruct a;exact Raw).
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ (off a) (width a) _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) D) as Extract.
  change (StqWrite.cut (ArbBus.val st (packed t)) (off a) (width a) = word st (id (pin n a))) in Extract.
  pose proof (tap_bit d st H _ _ _ S) as Gate.

  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    Gate (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  unfold stored,incoming. fold t. rewrite <- pin_id,Cap,Enabled.
  change (StqWrite.cut (word st (id (gated t))) (off a) (width a) =
    if b then if flag st (id (alloc t)) then
      StqWrite.cut (word st (id (fresh t))) (off a) (width a)
    else word st (id (pin n a)) else 0).
  unfold word at 1. rewrite Q. destruct b.
  - destruct (flag st (id (alloc t)));[reflexivity|exact Extract].
  - destruct a;reflexivity.
Qed.
End NpcDeepIqTagEdge.
