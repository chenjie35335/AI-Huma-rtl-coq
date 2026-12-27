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
Import WbRobRetained.
From Huma Require Import HumaDutLdOwnerOrigin HumaDutMatchDispatch.

From Huma Require Import HumaDutLdOwnerUnique.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutNpcNextExpect HumaDutWbRobNonzero.

From Huma Require Import HumaDutNpcDeepPartSelect HumaDutNpcDeepPartMux HumaDutNpcDeepPartPeek
 HumaDutNpcDeepPartSC HumaDutStqFastTypeScShift HumaDutStqFastTypeQRing HumaDutStqFastTypeQRWindow
 HumaDutStqFastTypeQIdentity HumaDutNpcDeepPartSource HumaDutNpcNextLife HumaDutNpcNextDispatch
 HumaDutSqNextDispatch HumaDutSqNextUpdate HumaDutSqNextAlloc.
Module NpcDeepLdIqSc.
Import NpcDeepPartSelect StqFastTypeScShift NpcDeepPartMux.
Theorem source init env s j n : DutTrace.legal init env s j -> (0<j)%nat ->
 let st:=fst(s j) in StqFastTypeQRWindow.window st ->
 NpcDeepPartSource.read_sc st n -> NpcNextDispatch.ty st n mod 32=6.
Proof.
 intros L J st W (c&I&_&A&D).
 assert (Y:exists i p,(i<4)%nat /\ attached c i p).
 { assert (H0: exists x, In x (List.combine (seq O 4) paths) /\ attached c (fst x) (snd x)).
   { revert I. pose proof table as K. induction K as [|a b u v P K IH];[contradiction|].
     intros [E|E];[subst a;exists b;split;[now left|exact P]|destruct (IH E) as (z&M&G);exists z;split;[now right|exact G]]. }
   destruct H0 as [[i p] [M G]]. pose proof (in_combine_l _ _ _ _ M) as Z. apply in_seq in Z.
   exists i,p. split;[lia|exact G]. }
 destruct Y as (i&p&N&U&V&T&R&X&F&K).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 rewrite X in A. destruct (proj2 (proj2 (zero d st H _ _ U (zero d st H _ _ V
   (zero d st H _ _ T (primary d st H _ R))))) A) as [M E].
 pose proof (NpcDeepPartPeek.tag _ _ _ _ _ L N) as Eq. fold st in Eq. rewrite K,Eq,F,E in D.
 destruct (NpcDeepPartSC.selected _ _ _ _ L J M) as [P Q].
 destruct (W _ P Q) as (x&X0&C&Z&_).
 change (StqFastTypeQIdentity.stored st (target st)=Z.of_nat n) in D.
 unfold StqFastTypeQRing.store,StqFastTypeQRing.row,StqFastTypeQRing.idx in C.
 fold st in Z. rewrite <-Z,D,Nat2Z.id in C. exact (proj1 (Z.eqb_eq _ _) C).
Qed.

Import WbRobRetained NpcNextDispatch.
Theorem stored init env s j n t m : DutTrace.legal init env s j ->
 WbRobNonzero.allocated_lane s j n t m -> (n<128)%nat ->
 ty (fst(s j)) n mod 32=6 -> LdOwnerOrigin.kind_at (fst(s(S t))) m=6.
Proof.
 intros L [[J [A U]] [V R]] N C.
 assert (B:(n mod 8<8)%nat) by (apply Nat.mod_upper_bound;lia).
 assert (I:(n/8<16)%nat) by (apply Nat.div_lt_upper_bound;lia).
 assert (E:ty (fst(s(S(S t)))) n mod 32=6).
 { clear A V R. induction J as [|j J IH];[exact C|].
   apply (IH (DutEdge.previous _ _ _ _ L) ltac:(intros p W;apply U;lia)).
   pose proof (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ L B I)) as Y.
   change (ty (fst(s(S j))) n = SqNextUpdate.next (fst(s j)) (SqNextAlloc.route (n mod 8) (n/8)) 0 5 (ty (fst(s j)) n mod 32)) in Y.
   rewrite Y in C. unfold SqNextUpdate.next in C.
   rewrite (NpcNextLife.fire _ _ N),(U j ltac:(lia)) in C.
   destruct (SqNextUpdate.running (fst(s j)));[|discriminate].
   rewrite Z.mod_mod in C by lia. exact C. }
 pose proof (prefix _ _ _ _ _ L J) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 assert (M:(8*(n/8)+n mod 8=n)%nat) by (symmetry;apply Nat.div_mod;lia).
 destruct (LdOwnerUnique.joint _ _ H _ _ _ B I V ltac:(rewrite M;exact R)) as [F K].
 unfold ty in E. destruct (SqNextUpdate.running (fst(s(S t)))) eqn:Y.
 - rewrite (proj1 (SqNextDispatch.allocated _ _ _ _ _ _ P B I Y F)),K in E.
   rewrite Z.mod_small in E;[exact E|].
   assert (F0:In (LdOwnerOrigin.decode m) MatchDispatch.dispatch) by (apply nth_In;exact (proj1 V)).
   assert (G:exists q, NpcNextExpect.wired (LdOwnerOrigin.decode m) q).
   { revert F0. generalize NpcNextExpect.checked. generalize NpcNextExpect.routes, MatchDispatch.dispatch.
     intros xs ys W. induction W;[contradiction|].
     intros [<-|Z];[eauto|apply IHW;assumption]. }
   destruct G as [q [Z [_ [Y0 _]]]]. unfold LdOwnerOrigin.kind_at. rewrite Z.
   exact (proj1 (PhysicalPc.get _ _ H _ _ _ _ Y0)).
 - rewrite (proj1 (SqNextUpdate.on_trace _ _ _ _ _ _ P B I)) in E.
   unfold SqNextUpdate.next in E. rewrite Y in E. discriminate.
Qed.
End NpcDeepLdIqSc.
