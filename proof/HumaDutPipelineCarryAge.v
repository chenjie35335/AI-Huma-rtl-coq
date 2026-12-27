From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered.

From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStateNextLocal HumaDutWbRobNonzero.

From Huma Require Import HumaDutRobDoneCursor HumaDutEdge.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBHeldQuiet HumaDutStqFastTypeQBOrder
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutStqFastTypeQRRepair HumaDutRobDoneRecovery HumaDutRobDoneProgress HumaDutRobDoneCapacity
 HumaDutRobDoneHistory HumaDutWbRobEdge HumaDutRobDoneIndex HumaDutNpcDeepLifeWait
 HumaDutNpcDeepLifeWindow HumaDutNpcDeepTagMarked HumaDutNpcDeepTagOrder HumaDutCsrPathIqMoveIdle.
Import WbRobRetained StqFastTypeQRing StqFastTypeQBBirth.

Module PipelineCarryAge.
Lemma current st n : StateNextLocal.active st n -> RobRecover.resident st n.
Proof.
 intros [N [B _]]. split;[exact N|].
 exists (age st n). split;[split;[apply Z.mod_pos_bound;lia|exact B]|].
 unfold age,RobProgress.address. rewrite Z.add_mod_idemp_r by lia.
 replace (RobCursor.head st+(Z.of_nat n-RobCursor.head st)) with (Z.of_nat n) by lia. apply Z.mod_small;lia.
Qed.
Lemma advance init env s q n m :
 DutTrace.legal init env s (S q) -> (0<q)%nat ->
 DutTrace.signal (env q) reset_n_id 1 1 -> DutTrace.signal (env (S q)) reset_n_id 1 1 ->
 flag (fst(s q)) 89879=false -> RobRecover.resident (fst(s(S q))) m ->
 RobRecover.resident (fst(s q)) n -> age (fst(s q)) n<=age (fst(s q)) m ->
 (RobIndex.phy_pending (fst(s q)) n<>0 \/ flag (fst(s q)) 236994=true) ->
 WbRobEdge.replaced (fst(s q)) n=false /\ RobRecover.resident (fst(s(S q))) n /\
 age (fst(s(S q))) n<=age (fst(s(S q))) m.
Proof.
 intros L Q R Y F A B O D.
 split;[exact (NpcDeepLifeWindow.occupied _ _ _ _ _ L Q (proj2 B) (proj1 B))|].
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 assert (Running:NpcDeepLifeWindow.running env s q) by exact (conj (StqFastTypeQBHeldQuiet.rst _ _ R) F).
 destruct (NpcDeepLifeWindow.next _ _ _ _ L Running) as (V&_&_&C).
 pose proof (proj1 (proj2 (StqFastTypeQRAge.advance _ _ _ _ _ L R F A))) as E.
 assert (Survives:NpcDeepLifeWait.survives (fst(s q)) n).
 { intros M x X T. rewrite M in C. rewrite (RobRecover.suspended _ _ H M) in E.
   pose proof (proj1 (StqFastTypeQRAge.place _ _ (proj1 (RobCapacity.on_trace _ _ _ _ L)) A)).
   assert (idx (fst(s q)) x=n) by (unfold idx;rewrite T;lia).
   pose proof (relative (fst(s q)) x ltac:(unfold RobCapacity.valid in V;lia)) as E0.
   rewrite H1 in E0. lia. }
 assert (K:NpcDeepLifeWindow.holds (fst(s q)) n).
 { destruct D as [D|D].
   - exact (NpcDeepLifeWait.retained _ _ _ _ _ L Running (StqFastTypeQBHeldQuiet.rst _ _ Y) Survives D).
   - pose proof (proj1 (StqFastTypeQRRepair.repair _ _ H D F)) as M.
     intros x X T. rewrite M. exact (Survives M x X T). }
 assert (After:RobRecover.resident (fst(s(S q))) n) by
    exact (conj (proj1 B) (NpcDeepLifeWindow.advance _ _ _ _ _ L Running (proj2 B) K)).
 split;[exact After|]. pose proof (proj1 (proj2 (StqFastTypeQRAge.advance _ _ _ _ _ L R F After))). lia.
Qed.
Lemma preserved init env s j k r a b n :
 DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 branch env s j r a b -> (a<k /\ S(S k)<=j)%nat ->
 DutTrace.signal (env (S(S k))) reset_n_id 1 1 ->
 StateNextLocal.reserved (fst(s k)) n ->
 (forall d m,WbRobNonzero.allocated_lane s k n d m ->
   ~StqFastTypeQBOrder.younger a b (S d) m) ->
 flag (fst(s(S k))) 236994=true ->
 unallocated s k (S(S k)) n /\ RobRecover.resident (fst(s(S(S k)))) n.
Proof.
 intros L D [C B] T Y A O R.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
 pose proof (WbRobRetained.prefix _ _ _ _ (S k) L ltac:(lia)) as K1.
 pose proof (WbRobRetained.prefix _ _ _ _ (S(S k)) L ltac:(lia)) as K2.
 pose proof (current _ _ (proj1 A)) as F.
 destruct (CsrPathIqMoveIdle.original _ _ _ k n K ltac:(lia) A) as (d&m&p&h&G&_).
 pose proof (NpcDeepTagMarked.source init env s k (S d) n m K ltac:(intros x X;apply D;lia)
   (proj1 (proj1 G)) (proj2 G) (proj2 (proj2 (proj1 G))) F) as BR.
 assert (P:age (fst(s k)) n<=age (fst(s k)) r).
 { apply Z.nlt_ge. intro W. apply (O d m G).
   exact (NpcDeepTagOrder.ordered init env s k r n a b (S d) m K
     (conj (CsrPathIqOrdered.truncate env s a k j r ltac:(lia) C) B) BR W). }
 destruct (proj1 (proj2 C) k ltac:(lia)) as [R1 [F1 V1]].
 destruct (proj1 (proj2 C) (S k) ltac:(lia)) as [R2 [F2 V2]].
 destruct (advance _ _ _ _ _ _ K1 ltac:(lia) R1 R2 F1 V1 F P (or_introl (proj2 (proj2 (proj1 A)))))
  as [Z1 [U H]].
 destruct (advance _ _ _ _ _ _ K2 ltac:(lia) R2 Y F2 V2 U H (or_intror R)) as [Z2 [W _]].
 split;[|exact W]. intros v V. assert (v=k \/ v=S k) as [-> | ->] by lia;assumption.
Qed.
End PipelineCarryAge.
