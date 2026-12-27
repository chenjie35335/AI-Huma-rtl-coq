From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutStqFastTypeQPlain
 HumaDutStqFastTypeQBUnited HumaDutExDivTrace HumaDutPrf HumaDutDest HumaDutRobFlags.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathRefEdge HumaDutCsrPathRefBound
 HumaDutCsrPathRefReach HumaDutCsrPathRefConserve HumaDutCsrPathSnapRepair HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutCsrPathIqMoveReal HumaDutStateNextReusedTag.

From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutCsrPathFreeBudget.
Module CsrPathIqFillMass.
Import CsrPathRefEdge CsrPathRefVolume CsrPathFreeClaim CsrPathFreeBudget RobTally.
Local Opaque volume mass.
Lemma tally_le f g n:(forall i,(i<n)%nat -> f i=true -> g i=true) -> tally f n<=tally g n.
Proof.
 induction n as [|n IH];intro H;[reflexivity|]. cbn [tally].
 specialize (IH ltac:(intros i I;apply H;lia)). specialize (H n ltac:(lia)).
 destruct (f n),(g n);cbn [Z.b2z];try lia;discriminate (H eq_refl).
Qed.
Lemma bound init env s k j :DutTrace.legal init env s k ->
 StqFastTypeQPlain.no_atomic s k -> StqFastTypeQBUnited.pending env s k ->
 CsrPathIqLimitReach.separated env s k -> (0<j<k)%nat -> ExDivTrace.rst env j=true ->
 let st:=fst(s j) in mass st 8<=mass st O+8*(takes st-gives st).
Proof.
 destruct j as [|j];[lia|]. intros L N P S0 J R st.
 pose proof (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 assert (N0:StqFastTypeQPlain.no_atomic s (S j)) by (intros q m H;apply N;lia).
 assert (P0:StqFastTypeQBUnited.pending env s (S j)) by (intros q H;apply P;lia).
 pose proof (CsrPathIqLimitReach.guards _ _ _ _ L N P S0) as G.
 pose proof (CsrPathRefReach.established _ _ _ _ L N P G) as Safe.
 assert (Q:CsrPathRefConserve.safe env s (S j)) by (intros q H;apply Safe;lia).
 pose proof (CsrPathSnapRepair.retiring _ _ _ _ U N0 P0 (CsrPathRefConserve.sufficient _ _ _ _ U Q)) as T.
 pose proof (CsrPathIqLimitReach.counted _ _ _ _ L N P _ J R Q) as Count.
 destruct (G _ J R) as [Sep Lim].
 pose proof (CsrPathRefBound.high _ _ _ _ U Sep T Lim) as High.
 assert (A:tally (enter st) 8<=takes st).
 { apply tally_le. intros i I E. apply andb_prop in E as [B E].
   unfold alloc. rewrite B. destruct (RobFlags.on st i 87) eqn:X;[exfalso|reflexivity].
   destruct (CsrPathIqMoveReal.source _ _ _ _ U N0 P0 R _ I B X) as (r&D&V).
   set (v:=Prf.preg st i). change (v=CsrPathIqRatFlow.read s (S j) i r) in V.
   assert (Z:0<v<128).
   { assert (0<=v<128) by exact (bitSlice_bounds 95 102 (word st (Dest.row i))).
     assert (v<>0) by exact (T i I B). lia. }
   pose proof (proj2 (CsrPathIqRatCount.positive (CsrPathIqRatFlow.read s (S j) i) v 32)
     r ltac:(lia) (eq_sym V)) as Pos.
   rewrite <- (Count i ltac:(lia) v Z) in Pos.
   pose proof (High v ltac:(lia) i ltac:(lia)) as Top.
   change ((refs (fst(s(S j))) v i mod 8=?0)=true) in E.
   apply Z.eqb_eq in E. apply (Z.lt_neq _ _ Pos). exact (eq_trans (eq_sym E) (Z.mod_small _ _ (conj (Z.lt_le_incl _ _ Pos) Top))). }
 assert (B:gives st<=tally (leave st) 8).
 { apply tally_le. intros i I E.
   destruct (proj1 (StateNextReusedTag.on_trace _ _ _ _ _ U I) E) as [En Eq].
   unfold leave,zero,refs. cbv zeta in Eq. unfold st. rewrite En,Eq,Z.sub_diag. reflexivity. }
 rewrite CsrPathRefVolume.packet. lia.
Qed.
End CsrPathIqFillMass.
