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
From Huma Require Import HumaDutLdEnable.
Module PipelineLoadPfDemand.
Lemma via init env s j n t m:
 DutTrace.legal init env s j -> WbRobNonzero.allocated_lane s j n t m ->
 StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=5 ->
 LdOwnerOrigin.kind_at (fst(s(S t))) m=5.
Proof.
 intros L [[T _] [[M _] _]] P.
 pose proof (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) as K.
 assert (I:In (WbRobEnqueue.lane m) MatchDispatch.dispatch) by (apply nth_In;exact M).
 destruct (proj1 (Forall_forall _ _) WbRobOrdinary.latches _ I) as [X Y].
 destruct (DutEdge.at_edge _ _ _ _ K) as [e [G U]].
 rewrite <-P. exact (Capture.capture _ _ _ G U _ _ _ X).
Qed.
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
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists t m, WbRobGeneration.origin env s j n t m /\ WbRobNonzero.allocated_lane s j n t m /\
 LdOwnerOrigin.kind_at (fst(s(S t))) m=5 /\ CsrPathCompletion.delivery s j n t.
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (B & V & _).
 pose proof (proj1 (RobPort.coordinates _ _ V B)) as J. fold i old n in J.
 pose proof Code as O.
 assert (NZ:GprOrigin.source s j i<>0) by (intro Z;unfold x in O;rewrite Z in O;discriminate).
 assert (Tag:ExLoadRetire.robno old i=Z.of_nat n).
 { destruct j;[contradiction|]. exact (eq_trans (GprOriginLink.row_id _ _ _ _ _ P B)
     (GprOriginLink.retained _ _ _ _ n P J NZ)). }

 split;[exact Tag|].
 pose proof (StqFastTypeQNoA.plain _ _ _ _ P N) as NA.
 pose proof (proj1 (NpcDeepTagUnited.maintained _ _ _ _ P NA (FrontRetired.pending _ _ _ _ P NA))) as Dir.
 destruct (WbRobGeneration.source _ _ _ _ _ P (RobHistory.event_source _ _ _ _ _ L E Dir i (Nat.le_refl i))) as (t&m&Orig).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P Orig)) as A.
 assert (Ty:StqWrite.cut (WbRobOrdinary.packet s t m) 109 5=5).
 { pose proof (StqFastTypeReplay.row _ _ _ _ n P) as V0.
   pose proof (StqFastTypeNormal.clear _ _ _ _ _ L B E Tr) as Cl.
   pose proof (GprLastOp.allocated _ _ _ _ n t m P J A NZ) as Z.
   change (GprOrigin.source s j i=WbRobOrdinary.packet s t m) in Z.
   change (StqFastTypeEval.classes (x mod 128) (StqWrite.cut (GprOrigin.source s j i) 109 5)
    (StqFastTypeReplay.blocked (GprOrigin.source s j i)=?0)) in V0.
   destruct V0 as [_ V0]. rewrite Cl,O,Z in V0. now apply Z.eqb_eq. }
 exists t,m. split;[exact Orig|]. split;[exact A|]. split;[exact (via _ _ _ _ _ _ _ P A Ty)|].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 exact (CsrPathCompletion.once _ _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) Tr))
  Orig (WbRobLoadExpect.mask _ _ _ _ _ _ _ P A Ty)).
Qed.
End Opcode.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Theorem required:
 ExLoadRetire.robno old i=Z.of_nat n /\
 exists t m, WbRobGeneration.origin env s j n t m /\ WbRobNonzero.allocated_lane s j n t m /\
 LdOwnerOrigin.kind_at (fst(s(S t))) m=5 /\ CsrPathCompletion.delivery s j n t.
Proof.
 exact (by_opcode (proj1 (OrdinaryEntry.quiet _ _ _ _ L E F I)) (StqFastTypeStore.load_opcode _ K)).
Qed.
End Report.
End PipelineLoadPfDemand.
