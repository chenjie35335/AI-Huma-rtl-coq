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
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutStqFastTypeStore HumaDutIrqWinner.

From Huma Require Import HumaDutPipelineLoadPayload.
From Huma Require Import HumaDutStqDataVersion HumaDutAddMove.
From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgIssue HumaDutExLoadLast
 HumaDutExLoadRetire HumaDutPipelineLoadEffective HumaDutPipelineLoadPaHistory HumaDutWbRobRetained.
From Huma Require Import HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.

From Huma Require Import HumaDutPipelineLoadPaRoute HumaDutPipelineLoadAgOwner
 HumaDutPipelineLoadAgSent HumaDutPipelineLoadAgLatch HumaDutPipelineLoadAgStay HumaDutCsrPathFlow
 HumaDutRobDonePhysical HumaDutRobDonePort HumaDutGprOriginLink HumaDutGprLastOp
 HumaDutStqFastTypeRetire HumaDutWbRobNonzero HumaDutGprPositive HumaDutWbRobOrdinary
 HumaDutOrdinaryEntry HumaDutStqWrite.
From Huma Require Import HumaDutLoadCore HumaDutGuard HumaDutPipelineLoadPfEdge HumaDutPipelineLoadPfFold HumaDutRobFlags HumaDutSqNextFields HumaDutRobDoneCursor HumaDutRobDonePort HumaDutSqNextEntries HumaDutWbRobRest HumaDutDest HumaDutExLoadTimeline HumaDutWbRobEdge HumaDutRobDonePhysical.
From Huma Require Import HumaDutNpcDeepLifeWait HumaDutFrontRetired HumaDutNpcDeepTagUnited HumaDutWbRobGeneration HumaDutWbRobLoadExpect HumaDutCsrPathCompletion HumaDutStqFastTypeReplay HumaDutStqFastTypeNormal HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutLdOwnerOrigin HumaDutWbRobEnqueue HumaDutMatchDispatch HumaDutCapture HumaDutRobDoneHistory HumaDutWbRobTransition.
From Huma Require Import HumaDutPipelineLoadPfDemand HumaDutPipelineLoadPfExclusive HumaDutPipelineLoadPfClear HumaDutPipelineLoadPfClaim HumaDutNpcDeepLdIqSc HumaDutNpcDeepPartSource HumaDutWbRobCommit.
From Huma Require Import HumaDutLdEnable.
Module PipelineLoadPfFinal.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Let n:=RobPhysical.index old i.
Section Opcode.
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis Code:x mod 128=3.

Theorem by_opcode:
 exists k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Proof.
 destruct (PipelineLoadPfDemand.by_opcode _ _ _ _ L E N Tr Code) as (Tag&t&m&O&A&D&p&P&Clear&Cause&_).
 fold old i n in Tag,O,A,P,Cause,D.
 pose proof (DutEdge.previous _ _ _ _ L) as L0.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ L0 N) as B.
 destruct (WbRobGeneration.held _ _ _ _ _ _ O) as (_&J&_). destruct O as [[_ [Run U]] _].
 assert (Lp:=WbRobRetained.prefix _ _ _ _ p L0 ltac:(lia)).
 assert (Bp:StqFastTypeQPlain.no_atomic s p) by (intros a b H;apply B;lia).
 assert (Ap:WbRobNonzero.allocated_lane s p n t m).
 { destruct A as [[T0 [Y _]] M]. split;[|exact M]. split;[lia|]. split;[exact Y|].
   intros u R. apply U;lia. }
 assert (No:~NpcDeepPartSource.read_sc (fst(s p)) n).
 { intro X.
   destruct (NpcDeepTagUnited.shared _ _ _ _ Lp Bp (FrontRetired.pending _ _ _ _ Lp Bp)) as (_&_&W&_).
   pose proof (NpcDeepLdIqSc.stored _ _ _ _ _ _ _ Lp Ap J
       (NpcDeepLdIqSc.source _ _ _ _ _ Lp ltac:(lia) (W p ltac:(lia) (proj1 (Run p ltac:(lia)))) X)) as R.
   congruence. }
 assert (Start:ExLoadLast.winner (fst(s p)) (Z.of_nat n)<>None).
 { destruct Cause as [Y|Y].
   - exfalso. exact (PipelineLoadPfExclusive.only _ _ _ _ _ _ _ Lp Bp J Ap D Y).
   - exact (PipelineLoadPfClaim.winner _ _ _ _ _ Lp No Y). }
 assert (Ready:forall q,(p<=q<j)%nat -> ExLoadTimeline.reset (fst(s q))=false).
 { intros q R. destruct (Run q ltac:(lia)) as (G&Z&_).
   unfold ExLoadTimeline.reset. rewrite Z,(WbRobCommit.running _ _ _ _ (WbRobRetained.prefix _ _ _ _ q L0 ltac:(lia)) G).
   reflexivity. }
 assert (Done:forall r,(p<r<=j)%nat -> exists k b,ExLoadLast.final s r (Z.of_nat n) k b).
 { induction r as [|r IH];[lia|]. intros R.
   destruct (ExLoadLast.winner (fst(s r)) (Z.of_nat n)) eqn:W.
   - destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L0 ltac:(lia))) as [d H].
     destruct (PipelineLoadPfClear.issued _ _ _ H J (U r ltac:(lia)) (Ready r ltac:(lia)) ltac:(rewrite W;discriminate)) as [b V].
     exists r,b. split;[lia|]. split;[exact V|]. intros u V0. lia.
   - assert (p<>r) by (intros ->;contradiction).
     destruct (IH ltac:(lia)) as (k&b&T&Write&Rest).
     exists k,b. split;[lia|]. split;[exact Write|]. intros u V.
     destruct (Nat.eq_dec u r) as [->|Ne];[exact (conj (Ready r ltac:(lia)) W)|apply Rest;lia]. }
 rewrite Tag. exact (Done j ltac:(lia)).
Qed.
End Opcode.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Theorem complete:
 exists k b,ExLoadLast.final s j (ExLoadRetire.robno old i) k b.
Proof.
 exact (by_opcode (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) (StqFastTypeStore.load_opcode _ K)).
Qed.
End Report.
End PipelineLoadPfFinal.
