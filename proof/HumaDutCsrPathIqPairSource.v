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

From Huma Require Import HumaDutWbRobRetained HumaDutRobDoneHistory HumaDutRobDoneRecovery
 HumaDutStqFastTypeQBBirth HumaDutStqFastTypeQBDSample HumaDutWbRobGeneration.
Import WbRobRetained StqFastTypeQBBirth StqFastTypeQBDSample.
From Huma Require Import HumaDutRobDoneSurvivor HumaDutStateNextLocal HumaDutStateNextSource
 HumaDutWbRobNonzero HumaDutCsrPathCompletion HumaDutStqFastTypeQBOrigin.
From Huma Require Import HumaDutStateNextWindow HumaDutStateNextFree HumaDutWbRobOrdinary
 HumaDutStateNextInput HumaDutStateNextDepth HumaDutStateNextMux HumaDutStqWrite HumaDutWbRobEnqueue
 HumaDutRobDoneIndex HumaDutWbRobOwned HumaDutStateNextOwner HumaDutCsrPathIqMoveIdle.
Import StateNextWindow.
Module CsrPathIqPairSource.
Import StateNextInput WbRobNonzero.
Definition hand env s j n p m h v :=
 (exists t d,allocated_lane s j n t m /\ StateNextSource.selected env s m t p /\
   branch env s j n (S t) m /\ sampling env s (S t) m d p) /\
 StateNextFree.grant (fst(s p)) m v h.
Definition owns (env:nat->State) (s:nat->IFF) j n :=
 RobRecover.resident (fst(s j)) n /\ recorded_tag (fst(s j)) n<>0 /\
 (RobIndex.phy_pending (fst(s j)) n<>0 \/
   forall t m,allocated_lane s j n t m -> WbRobOrdinary.ordinary s t m).
Lemma active env s j n:StateNextLocal.reserved (fst(s j)) n -> owns env s j n.
Proof.
 intros [[N [W P]] Z]. exact (conj (conj N (proj1 (RobSurvivor.member _ _ N) W)) (conj Z (or_introl P))).
Qed.
Theorem original init env s k n :
 DutTrace.legal init env s k -> (0<k)%nat -> owns env s k n ->
 let a:=recorded_tag (fst(s k)) n in
 exists t m p h, allocated_lane s k n t m /\ StateNextSource.selected env s m t p /\
   elim (fst(s p)) m=false /\ StateNextFree.grant (fst(s p)) m a h.
Proof.
 intros L K [[N _] [Z Pending]] a.
 destruct (StateNextOwner.recorded _ _ _ _ _ a L K N eq_refl Z) as (t&u&[[T [R Q]] C]&M&E&_).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d X].
 destruct (proj1 (WbRobEnqueue.allocation d _ n u X N) (conj R C)) as [i [U ->]].
 pose proof (proj1 (proj1 U)) as I.
 change (WbRobOwned.rename s t i=a) in E.
 destruct (StateNextSource.source _ _ _ _ i (prefix _ _ _ _ t L ltac:(lia)) I
    ltac:(rewrite E;exact Z)) as [p [S0 P]].
 assert (Lane:allocated_lane s k n t i) by exact (conj (conj T (conj R Q)) U).
 change (fst (packet (fst (s t)) i)=a) in E.
 assert (B:StqWrite.cut (WbRobOrdinary.packet s t i) 132 1=Z.b2z (elim (fst(s p)) i))
   by exact (f_equal snd P).
 rewrite P in E.
 destruct (elim (fst (s p)) i) eqn:F.
 - exfalso. destruct Pending as [Pending|Ord].
   + exact (Pending (CsrPathIqMoveIdle.idle _ _ _ _ _ _ _ _ L N Lane Z S0 F B)).
   + pose proof (proj2 (Ord t i Lane)) as Zero. rewrite B in Zero;discriminate.
 - change (alloc (fst(s p)) i=a) in E.
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p L ltac:(pose proof (proj1 S0);lia))) as [e Y].
   pose proof (StateNextMux.allocated _ _ Y i I) as D.
   unfold StateNextMux.candidate_value in D. rewrite E in D.
   destruct D as [D|(h&Bh&V&A&G)];[exfalso;exact (Z D)|].
   exists t,i,p,h. refine (conj Lane (conj S0 (conj F _))).
   exact (conj Bh (conj (StateNextDepth.in_range _ _ Y _ Bh A) (conj V (conj A
       (eq_trans G (StateNextWindow.selected _ _ Y _ Bh)))))).
Qed.

Theorem source init env s j n : DutTrace.legal init env s j -> RobHistory.redirects env s j ->
 (0<j)%nat -> owns env s j n -> exists y b h,hand env s j n y b h (recorded_tag (fst(s j)) n).
Proof.
 intros L D J A. destruct (original _ _ _ _ _ L J A) as (t&b&y&h&T&Y&_&G).
 destruct (WbRobGeneration.source _ _ _ _ _ L
    (RobHistory.resident_source _ _ _ _ _ L J D (proj1 A))) as (v&m&V).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ L V)) as X.
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ L X T) as [-> ->].
 pose proof (proj1 (proj1 V)) as K. pose proof (proj1 (proj2 V)) as I.
 pose proof (prefix _ _ _ _ (S t) L ltac:(lia)) as Lt.
 destruct (StqFastTypeQBOrigin.dispatch _ _ _ _ _ Lt ltac:(lia) I) as (d&E&_).
 destruct (StqFastTypeQBDSample.held _ _ _ _ _ _ Lt (proj1 I) E) as (z&Sa&_).
 assert (y=z).
 { destruct Y as (J0&_&H&_&F). destruct Sa as (J'&_&H'&_&F'&_).
   destruct (Nat.lt_trichotomy y z) as [O|[O|O]];[|lia|].
   - rewrite (proj2 (F z ltac:(lia))) in H'. discriminate.
   - rewrite (proj2 (F' y ltac:(lia))) in H. discriminate. }
 subst z. exists y,b,h. split;[exists t,d;exact (conj T (conj Y (conj V Sa)))|exact G].
Qed.
End CsrPathIqPairSource.
