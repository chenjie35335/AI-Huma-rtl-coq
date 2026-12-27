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
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutStqFastTypePfEdge.
From Huma Require Import HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutPipelineLoadPfFlow HumaDutPipelineSyncPfFold HumaDutExLoadMux.
From Huma Require Import HumaDutWbRobCapture HumaDutMatchExtract.
Module PipelineSyncPfAlloc.
Import WbRobRest WbRobRetained WbRobAlloc MatchTree MatchDispatch MatchMux PipelineLoadPfEdge.
Lemma layout_tag st r  : StqWrite.cut (contents st (layout r)) 13 2 =0.
Proof.
  cbn [contents width_of_tree layout].
  repeat (rewrite StqWrite.cut_split by lia;
    cbv [Z.ltb Z.compare Pos.compare Pos.compare_cont Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double Z.pred_double Z.succ_double Z.double Pos.add Pos.add_carry Pos.succ]).
  reflexivity.
Qed.
Lemma incoming start env snapshots j n :
  DutTrace.legal start env snapshots j -> (n<128)%nat ->
  StqWrite.cut (word (fst (snapshots j)) (id (fresh (WbRobEdge.entry n)))) 13 2=0.
Proof.
 intros L N. destruct (WbRobOrigin.bank _ N) as [A I].
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. set (st:=fst(snapshots j)) in *.
 destruct (proj1 (Forall_forall _ _) MatchRoutes.all _ I) as [V P].
 rewrite A. destruct (MatchPath.route n) as [|b tail];[discriminate P|].
 cbn [MatchPath.headbank].
 assert (T:Forall (fun r => well (layout r)) (map src_lane (b::tail))).
 { rewrite P. apply Forall_rev. exact MatchDispatch.checked. }
 pose proof (proj2 (decode d st H _ V (proj1 (Forall_map _ _ _) T))) as W.
 change (rd d st (id (res b)) = value 146 (eval st (b::tail))) in W.
 rewrite (proj1 (typed _ _ H _ _ _ _ (width_of _ _ _ (proj1 V)))) in W.
 unfold word at 1. rewrite W.
 change (StqWrite.cut (eval st (b::tail)) 13 2=0).
 unfold eval. destruct (chosen st (b::tail)) as [r|];[apply layout_tag|reflexivity].
Qed.
Lemma allocated start env snapshots j n slot :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  flag st PhysicalGuard.running=true -> WbRobEdge.replaced st n=true ->
  word after (key n slot)=0.
Proof.
  intros L N st after On Skip.
  destruct (WbRobEdge.physical _ N) as (_ & _ & _ & B & W & D & S & F & M & R & _).
  pose proof (at_n n N slot) as C.
  set (t := WbRobEdge.entry n). fold t in B,W,S,F,M,R,D,C.
  destruct (DutEdge.at_edge _ _ _ _ L) as [e [G U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [X Y]]].
  destruct (Y _ _ _ Retire.reset_row) as [z [Z V]]. destruct (bool1 z Z) as [b ->].
  assert (I : rd d st 2 = value 1 (Z.b2z b)) by exact (eq_trans (X _ _ _ Retire.reset_row) V).
  assert (Enabled : flag st PhysicalGuard.running = b).
  { destruct (Retire.reset_path _ _ b H I) as [_ Q]. fold st in Q.
    unfold flag,word. rewrite Q. destruct b;reflexivity. }
  assert (FF : Capture.ff 1 (tapped (pin n slot) 1) (fragment t slot)).
  { split;[reflexivity|]. split;[lia|]. split; [|exact C].
    split; [exact (width_of _ _ _ R)|destruct slot;cbn;lia]. }
  pose proof (Capture.capture e st after G U _ _ _ FF) as Raw.
  assert (Cap : word after (id (pin n slot)) = StqWrite.cut (word st (id (gated t))) (off slot) 1) by (exact Raw).
  pose proof (available _ B) as VB.
  pose proof (ArbBus.evaluate d st _ H VB) as GB. rewrite W in GB.
  pose proof (ArbBus.slice d st _ 12 7 _ H VB ltac:(lia) ltac:(lia)
    ltac:(rewrite W;lia) D) as Extract.
  change (StqWrite.cut (ArbBus.val st (packed t)) 12 7 = word st (id (last7 t))) in Extract.
  pose proof (tap_bit d st H _ _ _ S) as Gate.

  pose proof (LoadLogic.mux d st H _ _ _ 146 _ _ _ _ _ _ M ltac:(lia)
    Gate (PhysicalPc.get d st H _ _ _ _ F) GB) as J.
  pose proof (masked_value d st H _ 146 _ b _ R ltac:(lia) (proj1 J) I (proj2 J)) as Q.
  rewrite (proj1 (typed d st H _ _ _ _ (width_of _ _ _ R))) in Q.
  rewrite Enabled in On. subst b. unfold WbRobEdge.replaced,WbRobCapture.reuse in Skip. fold t in Skip.
  rewrite <- pin_id,Cap. unfold word at 1. rewrite Q.
  change (StqWrite.cut (if flag st (id(alloc t)) then word st (id(fresh t)) else ArbBus.val st (packed t)) (off slot) 1=0).
 rewrite Skip. pose proof (incoming _ _ _ _ n (DutEdge.previous _ _ _ _ L) N) as C0. fold st t in C0. unfold StqWrite.cut in C0.
 destruct slot.
 - change (StqWrite.cut (word st (id (fresh t))) (13+1) 1=0).
   rewrite <- (MatchExtract.nested _ 13 2 1 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),C0. reflexivity.
 - change (StqWrite.cut (word st (id (fresh t))) (13+0) 1=0).
   rewrite <- (MatchExtract.nested _ 13 2 0 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)),C0. reflexivity.
Qed.
End PipelineSyncPfAlloc.
