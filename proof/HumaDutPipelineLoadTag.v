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
From Huma Require Import HumaDutCsrPathFreeRetire HumaDutCsrPathGpr HumaDutPipelineDestination
 HumaDutPrf HumaDutPipelineLoadAddress HumaDutGprCommit HumaDutCsrIrq.
Module PipelineLoadTag.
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

Let n:=RobPhysical.index old i.
Theorem nonzero:PipelineLoadReport.safe env s j -> bitSlice x 7 12<>0 -> Prf.preg old i<>0.
Proof.
 intros Safe Ne.
 
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof (StqFastTypeStore.load_opcode _ K) as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E _ _
  (CsrPathSnapAllow.clean _ _ _ _ _ P (or_intror (StqFastTypeQNoA.plain _ _ _ _ P N)))).
 - pose proof (proj1 (PipelineLoadAddress.address _ _ _ _ L E N F I K Safe)) as Y.
   fold old i x in Y. assert (D:GprCommit.destination old i<>0) by congruence.
   assert (W:forall u,DutTrace.legal init env s u -> GprOrigin.source s u i<>0 ->
    GprCommit.destination (fst(s u)) i=GprOrigin.destination (GprOrigin.source s u i)
       (RobFlags.exceptions (fst(s u)) i) (CsrIrq.taken (fst(s u)))).
   { intros [|u] G X;[contradiction|exact (GprOrigin.exact_destination _ _ _ _ _ G B)]. }
   rewrite <- (W j P NZ). exact D.
 - intros t m A. fold old i n in A.
  assert (Ty:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=5).
 { pose proof (StqFastTypeReplay.row _ _ _ _ n P) as V0.
   pose proof (StqFastTypeNormal.clear _ _ _ _ _ L B E (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I))) as Cl.
   pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Z.
   change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in Z.
   change (StqFastTypeEval.classes (x mod 128) (StqWrite.cut (GprOrigin.source s j i) 109 5)
    (StqFastTypeReplay.blocked (GprOrigin.source s j i)=?0)) in V0.
   destruct V0 as [_ V0]. rewrite Cl,O,Z in V0. now apply Z.eqb_eq. }

   refine (PipelineDestination.ordinary_kind _ _ _ t m
     (WbRobRetained.prefix _ _ _ _ t P ltac:(pose proof (proj1(proj1 A));lia))
     (proj1 (proj1 (proj2 A))) _). congruence.
Qed.
End Report.
End PipelineLoadTag.
