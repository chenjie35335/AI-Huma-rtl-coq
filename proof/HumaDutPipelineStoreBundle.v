From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutLoadDecode.
From Huma Require Import HumaDutFaultData HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineWidth HumaDutGprOrigin
 HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineStore.
From Huma Require Import HumaDutPipelineFetchReport HumaDutPipelineStorePorts
 HumaDutPipelineStoreMasks HumaDutStqWrite HumaDutPipelineAddress HumaDutPipelineStore
 HumaDutStqFastTypeQBSingleChecker.

From Huma Require Import HumaDutStqTrace HumaDutStqHistory HumaDutStqStaHistory HumaDutStqStaResult
 HumaDutStqStaWitness HumaDutStqFastTypeQBFPacket HumaDutFrontRetired HumaDutMatchReplay
 HumaDutLoadAddress HumaDutStqFastPayload HumaDutStoreDecode HumaDutStqFastOutputs HumaDutEdgeRetire
 HumaDutStoreLanes HumaStore.
From Huma Require Import HumaDutStqFastTypeQBHeldChecker HumaDutStoreDecodeData HumaDutMemStep HumaDutStqWrite.
From Huma Require Import HumaDutPipelineStoreStrobe HumaDutPipelineStoreReport
 HumaDutPipelineStoreExact HumaDutPipelineStoreChecker HumaDutPipelineOrdinaryExact
 HumaDutPipelineSv32Store HumaDutPipelineClosure HumaDutChecker.
From Huma Require Import HumaDutPipelineStoreLanes HumaDutPipelinePulseStore
 HumaDutPipelinePulseEvidence HumaDutPipelineStoreControl HumaDutPipelineRegular
 HumaDutPipelineIrqAdmits HumaDutPipelineTrapEvent HumaDutIrqExact HumaDutCsrIrq HumaDutLdEnable.
Module PipelineStoreBundle.
Import StqProtocol PipelineStoreStrobe.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let q:=StqTrace.qid old i.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:StqProtocol.stores (LoadHistory.key x)=true.
Lemma N:StqFastTypeQNoA.rv32im s j. Proof. intros a b U;apply N0;lia. Qed.
Let F:=PipelineRegular.store_quiet _ _ _ _ L E N0 T K.
Definition conditions:=~PipelineIrqAdmits.missed old /\ PipelineStoreReport.safe env s j /\
 (PipelinePulseEvidence.store_fault env s j -> PipelineStoreExact.agree old st i).
Definition ports:=forall n,(17<=n<=26 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n.
Lemma admits:ports -> IrqWinner.admits old.
Proof.
 intro P. apply (proj1 (IrqExact.presence_iff _ _ _ _ _ L E)).
 exact (proj1 (proj1 (PipelineTrapEvent.arbitration _ _ _ _ L E)
   (conj (P 25%nat ltac:(lia)) (P 26%nat ltac:(lia))))).
Qed.
Lemma agreement (I:IrqWinner.admits old) (D:PipelineStoreReport.safe env s j):
 (PipelinePulseEvidence.store_fault env s j -> PipelineStoreExact.agree old st i) ->
 PipelineStoreExact.agree old st i.
Proof.
 intro Q. destruct (PipelinePulseStore.priority _ _ _ _ L E N0 F I K) as [W|W].
 - exact (Q W).
 - pose proof (proj1 (proj2 W D)) as P.
   exact (proj1 (PipelineStoreExact.signals _ _ _ _ L E N0 F I K D)
     (conj (P 21%nat ltac:(lia)) (P 23%nat ltac:(lia)))).
Qed.
Theorem exact:ports <-> conditions.
Proof.
 split.
 - intro P. pose proof (admits P) as I.
   pose proof (proj1 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) (P 25%nat ltac:(lia))) as D.
   exact (conj (proj1 (PipelineIrqAdmits.exact _) I) (conj D (fun _=>
     proj1 (PipelineStoreExact.signals _ _ _ _ L E N0 F I K D)
       (conj (P 21%nat ltac:(lia)) (P 23%nat ltac:(lia)))))).
 - intros (M&D&Q) n B. pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
   pose proof (proj2 (PipelineSv32Store.store25 _ _ _ _ L E N F I K) D) as P.
   destruct (Nat.eq_dec n 25) as [->|X];[exact P|].
   destruct (Nat.eq_dec n 26) as [->|Y].
   { exact (proj2 (proj2 (PipelineTrapEvent.pair _ _ _ _ L E))
       (proj2 (IrqExact.presence_iff _ _ _ _ _ L E) I)). }
   destruct (proj2 (PipelineStoreExact.signals _ _ _ _ L E N0 F I K D) (agreement I D Q)) as [A Z].
   destruct (Nat.eq_dec n 21) as [->|U];[exact A|].
   destruct (Nat.eq_dec n 23) as [->|V];[exact Z|].
   destruct D as (Ft&Al&Pr).
   exact (PipelineSv32Store.priority _ _ _ _ L E N F I K n Ft Al Pr ltac:(lia)
     ltac:(intros;lia) ltac:(intros;lia)).
Qed.
Theorem lanes:conditions -> PipelineStoreReport.lanes env s j.
Proof.
 intros (M&D&Q). pose proof (proj2 (PipelineIrqAdmits.exact _) M) as I.
 exact (PipelineStoreLanes.payload _ _ _ _ L E N F I K D (agreement I D Q)).
Qed.
End Report.
End PipelineStoreBundle.
