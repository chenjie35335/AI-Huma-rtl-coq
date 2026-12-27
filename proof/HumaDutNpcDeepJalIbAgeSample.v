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
From Huma Require Import HumaDutStqWrite.
Module NpcDeepJalIbAgeSample.
Import WbRobMask WbRobRest WbRobRetained .
Lemma capture start env snapshots j n (l g:ReadZero.link) o w :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  0<=o -> 0<w -> o+w<=146 ->
  let row:=WbRobEdge.entry n in
  ArbBus.field (packed row) o w=Some (Some (tapped g w)) ->
  row_at cells (ReadZero.page l) (idx l)=Some (RV.Eqn (id l) w true None
    (RV.resize w (tap_expr w (ReadZero.t (gated row) 146 o)))) ->
  let st:=fst (snapshots j) in let after:=fst (snapshots (S j)) in
  word after (id l) = if flag st PhysicalGuard.running then
    if WbRobEdge.replaced st n then StqWrite.cut (word st (id (fresh row))) o w
    else word st (id g) else 0.
Proof.
  intros L N Lo Wd Hi row D C st after. unfold row in *.
  destruct (WbRobEdge.physical _ N) as (_ & _ & _ & B & W & _ & S & F & M & R & _).
  set (t := WbRobEdge.entry n). fold t in B,W,S,F,M,R,D,C.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff w (tapped l w) (ReadZero.t (gated t) 146 o)).
  { split;[reflexivity|]. split;[lia|]. split; [|unfold Capture.rhs,Capture.shifted;cbn [offset size ReadZero.t];rewrite Bool.andb_false_r;exact C].
    split; [exact (width_of _ _ _ R)|unfold Capture.len,Capture.shifted;cbn [offset size ReadZero.t];rewrite Bool.andb_false_r;cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Raw.
  assert (Cap : word after (id l) = StqWrite.cut (word st (id (gated t))) o w) by (unfold Capture.sample,Capture.shifted in Raw;cbn [offset size ReadZero.t] in Raw;rewrite Bool.andb_false_r in Raw;exact Raw).
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ o w _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) D) as Extract.
  change (StqWrite.cut (ArbBus.val st (packed t)) o w = word st (id g)) in Extract.
  pose proof (tap_bit d st H _ _ _ S) as Gate.

  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    Gate (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  fold t. rewrite Cap,Enabled.
  change (StqWrite.cut (word st (id (gated t))) o w =
    if b then if flag st (id (alloc t)) then
      StqWrite.cut (word st (id (fresh t))) o w
    else word st (id g) else 0).
  unfold word at 1. rewrite Q. destruct b.
  - destruct (flag st (id (alloc t)));[reflexivity|exact Extract].
  - unfold StqWrite.cut,bitSlice. rewrite Z.shiftr_0_l,Z.land_0_l. reflexivity.
Qed.
End NpcDeepJalIbAgeSample.
