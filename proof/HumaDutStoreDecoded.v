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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutStqFastOrigin HumaDutStqStaOrigin
 HumaDutStqStaWitness HumaDutStqFastCombined HumaDutStqDataVersion HumaDutStqTrace
 HumaDutSqNextReplay HumaDutSqNextPermit HumaDutSqNextGeneration HumaDutMatchRobPath
 HumaDutSqNormal HumaDutMemStep HumaDutUpstream HumaDutStoreBus HumaDutStoreTrace
 HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace HumaDutSlotsBank2
 HumaDutCapture3 HumaDutSlotsBank3 HumaDutCapture2 HumaDutCapture1 HumaDutSlotsBank1 HumaDutNoWrite HumaDutCommit HumaDutStqFastCode HumaDutStqFastSingle HumaDutStqFastPayload HumaDutStqFastOutputs HumaDutStqFastChecker HumaDutStoreLanes
 HumaDutDestTrace HumaDutStoreDecode HumaDutStoreDecodeData HumaDutLoadAddress HumaStore HumaDutGprNoRd.
From Huma Require Import HumaDutStoreRetirement HumaDutStqFastTypeStore HumaDutStqFastTypeNormal HumaDutGprOriginCommit HumaDutStoreBank
 HumaDutCsrRoute HumaDutCsrNormalMasks HumaDutRefinement.
From Huma Require Import HumaDutStqFastTypeAmoLife HumaDutStqFastTypeQOwned HumaDutStqFastTypeQTag HumaDutRobDoneHistory HumaDutStqFastTypeQBJointRedirect HumaDutStqFastTypeQNoA HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCommitNoFlush.
From Huma Require Import HumaDutSharedIssue HumaDutStqFastTypeQBCpControl.
From Huma Require Import HumaDutStqFastTypeQBPayloadControl HumaDutStqFastTypeQBDFinal.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutStqFastTypeQBHeldPacket.
From Huma Require Import HumaDutStqDataResolve HumaDutMemStep.
Module StoreDecoded.
Import StqProtocol Sequential.
Definition packet env s j i :=
 let old:=fst (s j) in let q:=StqTrace.qid old i in
 let x:=fetch env s j i in let op:=LoadHistory.key x in
 stores op=true /\ MatchRobPath.agreement env s j i /\
 GprOriginCommit.consistent env s j i /\

 SqNextPermit.contract s j i /\ StqStaOrigin.address_ok env s j q /\
 StqStaWitness.width_path env s j q x /\
 (StqFastCombined.writer env s j q (bits op) (StqDataVersion.rs2 old j i x) \/
  StqDataResolve.agrees env s j q (bits op) (MemStep.operand (fst(s(S j))) i x)).
Definition issued env s j i :=
 let old:=fst (s j) in let q:=StqTrace.qid old i in
 let x:=fetch env s j i in let op:=LoadHistory.key x in
 stores op=true /\ FrontRetired.matching env s j i /\

 (((GprOriginCommit.consistent env s j i /\ StqFastTypeAmoLife.contract env s j i) \/
  (RobHistory.redirects env s j /\ StqFastTypeQOwned.contract env s j i /\
   StqFastTypeQTag.generation env s j i) \/
  SharedIssue.history env s j) /\ StqFastTypeQBPayloadControl.packet env s j i x \/
  (StqFastTypeQNoA.rv32im s j /\
   PipelineStore.inputs env s j i x)).
Definition normal env s j i :=
 let old:=fst (s j) in let st:=fst (s (S j)) in
 LdEnable.trap old=false /\ word st 208728=0 /\ word st 99521=0 /\
 word old 89879=0 /\ (exists k,MatchSource.provenance_at env s j i=MatchFront.Sent k) /\
 packet env s j i.

Section Trace.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let st:=fst (s (S j)).
Let old:=fst (s j).
Let i:=Slots.slot (env (S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env (S j)) old i.
Lemma issued_packet :
 LdEnable.trap old=false -> word st 208728=0 -> word st 99521=0 ->
 issued env s j i -> packet env s j i.
Proof.
 intros T X Y (Op & M0 & W0).
 pose proof (FrontRetired.agreement _ _ _ _ _ (DutEdge.previous _ _ _ _ L) M0) as R.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 assert (B:LoadDecode.accepted st=true) by
  (unfold LoadDecode.accepted,flag;rewrite X,(NpcFetch.normal_fetch d st H A X Y);reflexivity).
 pose proof (proj2 (MatchRobPath.reduction _ _ _ _ L E) R) as M.
 pose proof (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror B)) as D.
 change (MatchReplay.dispatched s j i=fetch env s j i) in D.
 assert (Z:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by (rewrite D;exact Op).
 assert (H0 : ((GprOriginCommit.consistent env s j i /\ StqFastTypeAmoLife.contract env s j i) \/
  (RobHistory.redirects env s j /\ StqFastTypeQOwned.contract env s j i /\
   StqFastTypeQTag.generation env s j i) \/ SharedIssue.history env s j) /\
  StqFastTypeQBHeldPacket.packet env s j i (fetch env s j i)).
 { destruct W0 as [[P V]|(N&U)];[exact (conj P (StqFastTypeQBHeldPacket.original _ _ _ _ _ V))|].
   pose proof (DutEdge.previous _ _ _ _ L) as Prev.
   split;[right;right;exact (FrontRetired.history _ _ _ _ Prev N)|].
   exact (StqFastTypeQBHeldPacket.reduce _ _ _ _ _ _ L E
     (StqFastTypeQNoA.plain _ _ _ _ Prev N) (FrontRetired.pending _ _ _ _ Prev (StqFastTypeQNoA.plain _ _ _ _ Prev N)) T Z I D
     (PipelineStore.reduce _ _ _ _ _ _ L E I (StqFastTypeQNoA.plain _ _ _ _ Prev N) D U)). }
 destruct H0 as [P Q].
 assert (K:GprOriginCommit.consistent env s j i).
 { destruct P as [[K _]|[[Dr _]|Bh]];[exact K|right;exact (RobHistory.valid_redirect _ _ _ _ Dr)|].
   exact (SharedIssue.consistent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) (or_intror Bh)). }
 pose proof (proj2 (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ _ L I E T K))
   (StqFastTypeStore.store_opcode _ Z)) as Code.
 refine (conj Op (conj R (conj K (conj _ Q)))).
 destruct P as [[_ P]|[[Red [Own Gen]]|Plain]].
 - exact (StqFastTypeAmoLife.permit _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I P).
 - exact (StqFastTypeQTag.stores _ _ _ _ _ _ L E Red Code Z
     (StqFastTypeQOwned.owned _ _ _ _ _ L E Red (proj1 (proj1 (orb_false_iff _ _) T)) Own) Gen).
 - destruct Plain as [A0 [P0|P0]].
   + exact (StqFastTypeQBCpControl.ordinary _ _ _ _ _ L E T Z A0
       (SharedIssue.physical _ _ _ _ (DutEdge.previous _ _ _ _ L) A0 P0)).
   + exact (StqFastTypeQBJointRedirect.ordinary _ _ _ _ _ L E T Z A0
       (SharedIssue.protocol _ _ _ _ (DutEdge.previous _ _ _ _ L) P0)).
Qed.
Lemma decode : normal env s j i <-> StoreRetirement.normal env s j i.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 assert (J:(0<j)%nat).
 { destruct j;[|lia]. destruct E as [_ [R _]].
   destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z). }
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 split;intros (T & X & Y & F & S0 & Op & R & K & Rest);
   [pose (U:=conj (fun _ : i=O => CommitNoFlush.protected _ _ _ _ _ L E F) Rest)
   |pose (U:=proj2 Rest)];
   refine (conj T (conj X (conj Y (conj F (conj S0 (conj Op (conj R (conj _ U))))))));
   assert (B:LoadDecode.accepted st=true) by
    (unfold LoadDecode.accepted,flag;change (word st 208728=0) in X;
     rewrite X,(NpcFetch.normal_fetch d st H A X Y);reflexivity);
   pose proof (proj2 (MatchRobPath.reduction _ _ _ _ L E) R) as M;
   pose proof (proj1 (MatchSource.reduce_match _ _ _ _ L E) M (or_intror B)) as D;
   change (MatchReplay.dispatched s j i=fetch env s j i) in D;
   assert (Z:stores (LoadHistory.key (MatchReplay.dispatched s j i))=true) by (rewrite D;exact Op);
   [apply (proj2 (proj1 (StqFastTypeNormal.exact_codes _ _ _ _ _ L I E T K)));
     exact (StqFastTypeStore.store_opcode _ Z)
    |left;exact (proj1 (proj1 (StqFastTypeStore.store _ _ _ _ i P I J Z) K))].
Qed.
Theorem checker : normal env s j i ->
 Refinement.translation env s j i ->
 (CsrRoute.terminal st i=true -> CsrNormalMasks.changed (env j) old=false) ->
 PhysicalChecker.checked st.
Proof. intro N. exact (StoreBank.checker _ _ _ _ L E (proj1 decode N)). Qed.
End Trace.
End StoreDecoded.
