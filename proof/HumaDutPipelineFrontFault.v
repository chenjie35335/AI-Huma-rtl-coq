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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutWalkNextBareGroup HumaDutMatchSource HumaDutMatchDiagField
 HumaDutWalkNextBarePhase HumaDutNpcDeepJalIqNop HumaDutMatchDiagLive HumaDutMatchFront
 HumaDutIqWordTrace HumaDutNpcDeepJalIqOrigin HumaDutWalkNextIqOrigin.
From Huma Require Import HumaDutIqWordGroup HumaDutNpcDeepJalIqFirst
 HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqAbsent HumaDutNpcDeepJalIqGroup
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqCode HumaDutNpcDeepJalIqInstr
 HumaDutWbRobRetained HumaDutFrontPacket HumaDutMatchDiagTrace.
From Huma Require Import HumaDutPipelineIqFault.
Module PipelineFrontFault.
Import MatchFront MatchDiagField MatchDiagTrace.
Definition site l:=L (nth (Z.to_nat l) [160134;160145;160156;160166;160179;160190;160200;160211] 0)
 485 (Z.to_nat (11+3*l)).
Lemma wires l:0<=l<8 ->
 drives (site l) 1 (la (op (en (path l))) (node 159122)) /\
 ArbBus.field NpcDeepJalIqGroup.group (256+l) 1=
 Some (Some (Tap (id (site l)) 1 None (ReadZero.page (site l)) (idx (site l)))).
Proof.
 intros B. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as i.
 do 8 (destruct i;[vm_compute;split;reflexivity|]);lia.
Qed.
Lemma source d st l:observed d st -> 0<=l<8 ->
 StqWrite.cut (NpcDeepJalIqGroup.source st) (264+l) 1=1 ->
 StqWrite.cut (NpcDeepJalIqGroup.source st) (256+l) 1=view (WalkGroup.source st) Fault.
Proof.
 intros H B V. destruct (wires _ B) as [W F].
 assert (D:ArbBus.width NpcDeepJalIqGroup.group=617) by reflexivity.
 pose proof (ArbBus.slice d st _ (264+l) 1 _ H
      NpcDeepJalIqGroup.group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia)
      (NpcDeepJalIqAbsent.field_en _ B)) as G.
 assert (A:flag st (id (en (path l)))=true) by (apply Z.eqb_eq;exact (eq_trans (eq_sym G) V)).
 pose proof (tap_bit d st H _ _ _ (proj1 (taps _ B))) as E.
 pose proof (tap_bit d st H 159122 482 381 ltac:(vm_compute;auto)) as P.
 pose proof (ReadZero.logical d st H _ _ _ (flag st (id (en (path l)))) (flag st 159122) W E P) as J.
 rewrite A in J. cbn [andb] in J.
 refine (eq_trans (ArbBus.slice d st _ (256+l) 1 _ H
      NpcDeepJalIqGroup.group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia) F) _).
 change (word st (id (site l))=StqWrite.cut (WalkGroup.source st) 394 1).
 rewrite (proj1 (proj2 (proj2 (WalkGroup.fields _ _ H)))).
 unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ J)),(proj2 (PhysicalGuard.field _ _ _ _ P)). reflexivity.
Qed.
Theorem packet init env s j q h k t p l : DutTrace.legal init env s j -> 0<=l<8 ->
 FrontPacket.path env s j q h k t p ->
 NpcDeepJalIqHeld.valid (cycle s h) l ->
 word (cycle s h) (PipelineIqFault.stage l)=view (word (cycle s k) 177195) Fault.
Proof.
 intros L B (T&J&_&_&A&_&O&_) V.
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as P.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
 pose proof (NpcDeepJalIqFirst.live _ _ _ _ _ _ P B A V) as E.
 rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ K O) in E by lia.
 rewrite (PipelineIqFault.origin _ _ _ _ _ _ P B A),
   (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ K O) by lia.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [d H].
 exact (eq_trans (source d (WalkIqOrigin.cycle s t) l H B E)
   (eq_sym (proj2 (WalkIqOrigin.decode _ _ _ _ _ K O) Fault))).
Qed.
End PipelineFrontFault.
