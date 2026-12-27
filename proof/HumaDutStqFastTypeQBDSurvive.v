From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutNpcDeepLifeWait.
From Huma Require Import HumaDutNpcDeepTagMarked HumaDutWbRobEnqueue.

From Huma Require Import HumaDutStqFastTypeQBUnited HumaDutNpcDeepLifeWait.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal HumaDutStqDataIssue.

From Huma Require Import HumaDutStqFastTypeQBStdNormal.

From Huma Require Import HumaDutStqFastTypeQBDHistory.

From Huma Require Import HumaDutStqDataIssue HumaDutStqFastTypeQBStdNormal.
From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutStqFastTypeQBDMaskStep.
From Huma Require Import HumaDutStqFastTypeQBDMarked HumaDutStqFastTypeQBDAccept
 HumaDutStqFastTypeQBUnited HumaDutNpcDeepTagQueue HumaDutNpcDeepTagMarked HumaDutNpcDeepMaskBase
 HumaDutNpcDeepLifeWait HumaDutStqFastTypeQBDRead HumaDutStqFastTypeQBDLife.
Module StqFastTypeQBDSurvive.

Import StqFastTypeQBDHistory NpcDeepMaskBase WbRobRetained StqFastTypeQBDMask.
Theorem survives start env s j t m p k n q :
 DutTrace.legal start env s j -> (m<j)%nat -> RobHistory.redirects env s j ->
 StqFastTypeQBUnited.grants env s j -> StqDataIssue.supported p ->
 routed env s m p t k -> WbRobEnqueue.targets (fst (s (S t))) n k ->
 (S t<q<m)%nat -> unallocated s (S(S t)) q n -> NpcDeepLifeWait.survives (fst(s q)) n.
Proof.
 intros L M D G P (i&I&R&W) V Q U.
 pose proof (prefix _ _ _ _ m L ltac:(lia)) as O.
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 pose proof (StqFastTypeQBDRead.current _ _ _ _ H (proj1 (StqFastTypeQBStdNormal.wires _ P)) I R) as A.
 pose proof (StqFastTypeQBDLife.duration _ _ _ _ _ _ O I (proj1 W) A) as Run.
 pose proof (StqFastTypeQBDAccept.history _ _ _ _ _ _ O I (proj1 W) A q Q) as C.
 pose proof (prefix _ _ _ _ q L ltac:(lia)) as Y.
 destruct (Frame.at_edge _ _ _ _ Y) as [e J].
 apply (retain e _ n (pick (fst(s q)) 32 (deps i)) J).
 2:{ exact (detected _ _ _ J I C (proj2 (Run q ltac:(lia)))). }
 intros F x B. pose proof (proj1 (PhysicalPc.get _ _ J 236989 5 849 1017 ltac:(vm_compute;auto))) as K.
 unfold NpcDeepMaskBase.label. rewrite (StqFastTypeQBDMaskStep.taken _ _ _ _ J I K).
 destruct W as [[T [X [Z E]]] W].
 rewrite (proj2 (E q Q)).
 assert (W0:wrote env s q i t k).
 { split;[|exact W]. split;[lia|]. split;[exact X|]. split;[exact Z|]. intros;apply E;lia. }
 apply (StqFastTypeQBDMarked.tagged _ _ _ _ _ _ _ _ Y I W0 K).
 exact (NpcDeepTagMarked.marked start env s q (S t) n k (prefix _ _ _ _ (S q) L ltac:(lia))
    ltac:(intros r Z0;apply D;lia) (G q ltac:(lia)) (NpcDeepTagQueue.powered _ _ _ _ Y (proj1 (Run q ltac:(lia))))
    ltac:(lia) V U F x B).
Qed.
End StqFastTypeQBDSurvive.
