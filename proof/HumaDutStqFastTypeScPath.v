From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
Import StqUpdate StqWrite StqTrace.
From Huma Require Import HumaDutStqDataRows HumaDutStqDataStage HumaDutStqStaRows
  HumaDutStqStaStage HumaDutStqStaMux HumaDutStqStaFields HumaDutStqStaHistory
  HumaDutStqStaBare HumaDutStqStaDeferred HumaDutStqStaTrRows HumaDutStqStaTrMux.
Import StqDataRows StqStaRows StqStaStage StqStaReplay StqStaBare StqStaDeferred.
From Huma Require Import HumaDutStqStaRequest.
Import StqStaTrRows StqStaRequest.
From Huma Require Import HumaDutStqStaResult HumaDutStqStaReference HumaDutStqStaReg
  HumaDutLoadDecode HumaDutLoadAddress HumaDutLoadHistory HumaDutSeqCompare HumaDutStqProtocol.
Import StqStaStage StqStaReg.
From Huma Require Import HumaDutStqStaWitness HumaDutStqFastTypeScReg HumaDutSqNextControl HumaDutSqNextPermit
 HumaDutCsrIrq HumaDutReadRoute.
Module StqFastTypeScPath.
Local Opaque StqUpdate.all.
Lemma gate d st p k : observed d st -> at_pin (flop p 14) 1 -> at_pin k 1 ->
 drives (StqStaRows.atomic (source p)) 1 (VExprBinOp VBinLAnd (ref (flop p 14)) (ref k)) ->
 prior st p StqFastTypeScReg.atom=0 -> StqStaMux.val st (StqStaRows.atomic (source p))=0.
Proof.
 intros H A B D V.
 pose proof (StqWrite.flagbit d st H (flop p 14) A) as X.
 pose proof (StqWrite.flagbit d st H k B) as Y.
 assert (Z:flag_of st (flop p 14)=false).
 { change (word st (id (flop p 14))=0) in V. unfold flag_of,LoadLogic.flag. rewrite V. reflexivity. }
 rewrite Z in X.
 assert (R:PhysicalGuard.read d st (id (StqStaRows.atomic (source p))) false).
 { apply (compute _ _ H _ _ _ _ _ _ D).
   unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in X,Y. rewrite X,Y. destruct (flag_of st k);reflexivity. }
 unfold StqStaMux.val,word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ R)). reflexivity.
Qed.
Lemma plain d st p : observed d st -> member_port p ->
 prior st p StqFastTypeScReg.atom=0 -> StqStaMux.val st (StqStaRows.atomic (source p))=0.
Proof.
 intros H [<-|[<-|[<-|[]]]].
 - apply (gate d st p0 (Pin 94068 8 207) H);vm_compute;auto.
 - apply (gate d st p1 (Pin 94071 8 275) H);vm_compute;auto.
 - apply (gate d st p2 (Pin 94073 8 343) H);vm_compute;auto.
Qed.
Lemma low st r :
 cut (StqStaMux.packed st r) 0 1 = StqStaMux.val st (StqStaRows.atomic r) mod 2.
Proof. unfold StqStaMux.packed. do 3 (rewrite cut_split by lia;cbn [Z.ltb]). apply cut_zero;lia. Qed.
Definition ordinary env s j q :=
 StqStaWitness.latest env s j q (StqFastTypeScReg.carries env s).
Theorem plain_history start env s j q :
 DutTrace.legal start env s j -> 0<=q<64 -> ordinary env s j q ->
 SqNextControl.sc (SqNextPermit.controls s j q)=false.
Proof.
 intros L Q. induction j as [|k IH];[contradiction|].
 intros [A B]. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (StqStaMux.execute _ _ H _ Q) as [X Y].
 pose proof (StqStaHistory.route _ _ _ _ q P) as D.
 cbn [SqNextPermit.controls]. unfold SqNextControl.next,SqNextControl.fresh. rewrite A.
 cbn [SqNextControl.step SqNextControl.sc]. unfold SqNextControl.station,SqNextControl.atomic.
 rewrite X. unfold grab. rewrite Y. unfold StqStaMux.active,StqStaMux.packet. rewrite D.
 destruct (winner env s k q) as [p|] eqn:F;[|exact (IH P B)].
 pose proof (StqStaHistory.chosen _ _ _ _ _ F) as I.
 cbn [option_map]. rewrite low,(plain _ _ _ H I (StqFastTypeScReg.carried _ _ _ _ _ P I B)). reflexivity.
Qed.
End StqFastTypeScPath.
