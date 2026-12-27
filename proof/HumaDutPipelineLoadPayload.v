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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutCapture.
Import Bus Capture.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutCsrEvent.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutLdStep HumaDutLdEnable HumaDutLdRefine HumaDutLoadTrace
 HumaDutCapture3.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA
 HumaDutIrqWinner.

From Huma Require Import HumaDutLdStep.

From Huma Require Import HumaDutPipelineLoadPorts.
From Huma Require Import HumaDutPipelineStoreMasks HumaDutPipelineLoadReport HumaDutExLoadFields
 HumaDutExLoadResolve HumaDutExLoadAgFinal HumaDutLoadAddress.
Module PipelineLoadPayload.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Definition origin := ExLoadResolve.at_write s j i (LoadAddress.address st)
 (LoadHistory.bits (LoadHistory.key x)).
Lemma report : origin -> LdStep.payload old st i.
Proof.
 intro C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 assert (J:(0<j)%nat) by (destruct C as (k&b&[T _]&_);lia).
 destruct (ExLoadFields.on_trace _ _ _ _ i P B) as [R [W _]]. fold old in R,W.
 unfold LdStep.payload,LdStep.instruction.
 pose proof (PipelineStoreMasks.raw _ _ _ _ L E N) as Y. fold st i x in Y.
 rewrite R,W,Y. exact (proj2 (ExLoadResolve.equivalent _ _ _ _ _ _ _ P J B K) C).
Qed.
Lemma issued : ExLoadAgFinal.contract s j i (LoadAddress.address st) (LoadHistory.key x) -> origin.
Proof.
 intro C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as B. fold i in B.
 assert (J:(0<j)%nat) by (destruct C as (k&b&n&a&[T _]&_);lia).
 exact (proj1 (ExLoadResolve.equivalent _ _ _ _ _ _ _ P J B K)
    (ExLoadAgFinal.retire _ _ _ _ _ _ _ P J B K C)).
Qed.
Lemma read : PipelineLoadReport.safe env s j -> origin ->
 forall n,In n [17;19;20]%nat -> PhysicalEvent.passes st n.
Proof.
 intros (V&A&D) C n B. refine (LoadHistory.trace _ _ _ _ L _ n B). intro.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 destruct (LoadTrace.columns st i J) as [X [Y Z]].
 change (LoadHistory.history_ok st i). unfold LoadHistory.history_ok.
 unfold st in *. rewrite <- X, <- Y, <- Z, (Capture.previous _ _ _ _ _ _ _ L ld_en_ff),
   (Capture.previous _ _ _ _ _ _ _ L ld_addr_ff), (Capture.previous _ _ _ _ _ _ _ L ld_width_ff).
 refine (LdRefine.on_trace _ _ _ _ L E (PipelineLoadPorts.arbitration _ _ _ _ L E N F I K V A D) _).
 intro. split;[|intro;exact (report C)].
 pose proof (proj2 (PipelineLoadPorts.decoded _ _ _ _ L E N F I K)) as Ty.
 change (LdEnable.kind old i=5) in Ty.
 unfold LdStep.instruction. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N).
 fold old i x. rewrite Ty,K. reflexivity.
Qed.
Theorem priority : (PipelineLoadReport.safe env s j -> origin) ->
 ((forall n,(17<=n<=25 \/ 62<=n<=66)%nat -> PhysicalEvent.passes st n) <->
   PipelineLoadReport.safe env s j).
Proof.
 intro C. pose proof (PipelineLoadReport.priority _ _ _ _ L E N F I K) as P.
 split;[intro T;apply P;intros n B;apply T;lia|].
 intros S0 n B. destruct (Nat.eq_dec n 19) as [->|H];[apply read;auto;cbn;auto|].
 destruct (Nat.eq_dec n 20) as [->|G];[apply read;auto;cbn;auto|].
 exact (proj2 P S0 n ltac:(lia)).
Qed.
End Report.
End PipelineLoadPayload.
