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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBBirth
 HumaDutStqFastTypeQBLaneOrder HumaDutCsrPathIqVersionWriter HumaDutStqFastTypeQBDSample.
From Huma Require Import HumaDutStqFastTypeQBPaidResident HumaDutStqFastTypeQRRepair
 HumaDutRobDoneOffers HumaDutStqFastTypeQBBirth.
From Huma Require Import HumaDutWbRobEnqueue.
From Huma Require Import HumaDutCsrPathIqOrdered.

From Huma Require Import HumaDutCsrPathIqRoll.
From Huma Require Import HumaDutCsrPathIqPrefix HumaDutStqFastTypeQREdge.
Module CsrPathIqRollOrder.
Import StqFastTypeQBBirth StqFastTypeQBOrder StqFastTypeQBPaidResident CsrPathIqOrdered
 WbRobRetained StqFastTypeQBDSample CsrPathIqVersionWriter.
Lemma sampled init env s j h a b d t :
 DutTrace.legal init env s j -> branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 sampling env s a b d t -> writer env s j h t b.
Proof.
 intros L X S0. destruct a as [|a];[destruct S0 as [Q _];lia|].
 pose proof (proj1 (current _ _ _ _ _ _ X)) as N.
 destruct X as [[A [_ U]] V]. exists a,d. split;[|exact S0]. split;[|exact V].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S a) L ltac:(lia))) as [f H].
 split;[lia|exact (conj (proj1 (WbRobEnqueue.selected _ _ _ _ H N V)) U)].
Qed.
Lemma after init env s q a b j h v l y c:
 DutTrace.legal init env s v -> RobHistory.redirects env s v ->
 (q<j)%nat -> younger j h v l -> retired s j h -> retired s v l ->
 flag (fst(s q)) 236994=true ->
 branch env s q (slot (fst(s q))) a b ->
 branch env s j (RobPhysical.index (fst(s j)) h) a b ->
 writer env s v l y c -> (q<y)%nat.
Proof.
 intros L D J Y A B R X G W.
 destruct (source_generation _ _ _ _ _ _ _ L D B W) as (u&r&T&S0).
 destruct a as [|a].
 { pose proof (proj1 (proj1 X)) as E.
   pose proof (proj1 (proj2 (proj1 X)) O ltac:(lia)) as P.
   pose proof (StqFastTypeQREdge.positive _ _ _ _ (prefix _ _ _ _ O L ltac:(unfold younger in Y;lia)) (proj1 P)). lia. }
 pose proof (CsrPathIqOrdered.dispatch init env s j h v l a b u c L Y A B G T) as O.
 pose proof (prefix _ _ _ _ q L ltac:(unfold younger in Y;lia)) as K.
 unfold younger in Y. destruct (Frame.at_edge _ _ _ _ K) as [f H].
 pose proof (proj1 (proj1 T)) as U. pose proof (proj1 (proj2 T)) as I.
 assert (Q:(q<S u)%nat).
 { destruct (Nat.lt_trichotomy q (S u)) as [M|[M|M]];[lia| |].
   - subst q. pose proof (proj2 (proj1 (RobOffers.eligible _ _ H _ (proj1 I) (proj2 I)))). congruence.
   - exfalso. destruct (proj1 (proj2 (proj1 T)) q ltac:(lia)) as (P&F&N).
     pose proof (StqFastTypeQRRepair.repair _ _ H R F) as E.
     pose proof (proj1 (proj2 (StqFastTypeQBBirth.physical _ _ H (D q ltac:(lia) P E)))) as Eq.
     assert (Z:branch env s q (RobPhysical.index (fst(s v)) l) (S u) c)
       by exact (conj (truncate env s (S u) q v _ ltac:(lia) (proj1 T)) (proj2 T)).
     pose proof (StqFastTypeQBPaidResident.prior _ _ _ _ _ _ _ _ _ _ K X Z O) as T1.
     pose proof (CsrPathIqRoll.below _ _ _ _ _ (prefix _ _ _ _ (S q) L ltac:(lia)) P F (proj1 E) N) as T2.
     lia. }
 destruct (Nat.lt_ge_cases q y);[lia|].
 pose proof (prefix _ _ _ _ (S u) L ltac:(lia)) as Lu.
 destruct S0 as (Ty&_&_&_&Hold&_).
 pose proof (proj2 (CsrPathIqPrefix.before init env s y u c Lu (proj1 I)
   (StqFastTypeQBLaneOrder.active_offer _ _ _ _ _ Lu I) ltac:(lia)
   ltac:(intros;apply Hold;lia) q ltac:(lia))) as M.
 congruence.
Qed.
End CsrPathIqRollOrder.
