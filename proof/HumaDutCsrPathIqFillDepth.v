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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus.

From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathFreeClaim HumaDutCsrPathRefReach HumaDutCsrPathRefConserve
 HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutGprPermit HumaDutCsrPathRefBudget.

From Huma Require Import HumaDutStateNextPushIndex HumaDutStateNextPushRank.
From Huma Require Import HumaDutRobDoneTally HumaDutStateNextPushSpan.
From Huma Require Import HumaDutCsrPathRefPositive HumaDutCsrPathFreeBudget HumaDutCsrPathFreeCursor.
From Huma Require Import HumaDutCsrPathIqFillMass.
Module CsrPathIqFillDepth.
Import CsrPathRefVolume CsrPathFreeBudget CsrPathFreeCursor StateNextPushSpan WbRobRetained.
Definition depth st:=(word st 256300-cursor st) mod 128.
Definition bounds st:=128<=CsrPathRefPositive.mass st O+depth st /\ mass st O+8*depth st<=991.
Definition next st:=depth st+gives st-takes st.
Local Opaque mass CsrPathRefPositive.mass.
Lemma transition init env s j:DutTrace.legal init env s (S j) ->
 depth (fst(s(S j)))=if ExDivTrace.rst env j then next (fst(s j)) mod 128 else 95.
Proof.
 intro L. unfold depth at 1. rewrite (tail _ _ _ _ L),(CsrPathFreeCursor.step _ _ _ _ L).
 destruct (ExDivTrace.rst env j);[|reflexivity].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite (CsrPathFreeCursor.advanced _ _ H). unfold StateNextPushRank.position,next,depth,gives,takes.
 rewrite Zminus_mod_idemp_l,Zminus_mod_idemp_r. replace
   (word (fst(s j)) 256300+StateNextPushIndex.rank (fst(s j)) 8-
    (cursor (fst(s j))+RobTally.tally (CsrPathFreeClaim.alloc (fst(s j))) 8))
   with (word (fst(s j)) 256300-cursor (fst(s j))+StateNextPushIndex.rank (fst(s j)) 8-
    RobTally.tally (CsrPathFreeClaim.alloc (fst(s j))) 8) by lia.
 rewrite Zminus_mod, (Zminus_mod (_ mod _ + _) _ _),Zplus_mod_idemp_l. reflexivity.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis S0:CsrPathIqLimitReach.separated env s k.
Lemma preserved j:(0<j<k)%nat -> ExDivTrace.rst env j=true -> bounds (fst(s j)) ->
 depth (fst(s(S j)))=next (fst(s j)) /\ bounds (fst(s(S j))).
Proof.
 intros J R [B0 B1]. pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 pose proof (CsrPathRefReach.established _ _ _ _ L N P (CsrPathIqLimitReach.guards _ _ _ _ L N P S0) j J R) as W.
 pose proof (CsrPathRefConserve.next_mass _ _ _ _ U R W) as Lo. cbv zeta in Lo.
 pose proof (CsrPathIqFillMass.bound _ _ _ _ _ L N P S0 J R) as Hi. cbv zeta in Hi.
 pose proof (CsrPathRefPositive.start_mass (fst(s(S j)))).
 pose proof (CsrPathRefBudget.bound (fst(s(S j)))).
 pose proof (CsrPathRefBudget.update _ _ _ _ U) as X. rewrite R in X.
 assert (D:0<=next (fst(s j))<128) by (unfold next;lia).
 unfold bounds. rewrite (transition _ _ _ _ U),R,Z.mod_small by exact D. unfold next;lia.
Qed.
Theorem valid j:(0<j<=k)%nat -> bounds (fst(s j)).
Proof.
 induction j as [|j IH];intro J;[lia|]. pose proof (prefix _ _ _ _ (S j) L (proj2 J)) as U.
 destruct (ExDivTrace.rst env j) eqn:R.
 - assert (B:(0<j<k)%nat).
   { destruct j;[|lia]. change (MatchDecodeBus.powered (env O)=true) in R.
     rewrite (GprPermit.reset0 _ _ _ _ L) in R. discriminate. }
   exact (proj2 (preserved j B R (IH ltac:(lia)))).
 - unfold bounds. rewrite (transition _ _ _ _ U),(CsrPathRefBudget.update _ _ _ _ U),R.
   pose proof (CsrPathRefConserve.reset _ _ _ _ U R). lia.
Qed.
Theorem exact_step j:(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 depth (fst(s(S j)))=next (fst(s j)).
Proof. intros J R. exact (proj1 (preserved j J R (valid j ltac:(lia)))). Qed.
End Run.
End CsrPathIqFillDepth.
