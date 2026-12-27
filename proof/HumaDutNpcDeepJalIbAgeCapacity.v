From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero.
Import Bus Select ReadZero.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutMatchFtqLogic.

Import MatchFtqBus.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutCsrIrq.
Import ReadZero.

From Huma Require Import HumaDutMatchFront.
Import MatchFront.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutMatchPipeEdge.

Import MatchPipeEdge.

From Huma Require Import HumaDutNpcDeepJalIbRank.
Import NpcDeepJalIbRank.

From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.

Module NpcDeepJalIbAgeCapacity.
Definition ftq st:=word st 255825.
Definition alloc st:=Z.b2z (MatchFtqBus.enabled st).
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma free:size st<=64 -> good d st 7 (node 107995) (64-size st).
Proof.
 intro B. destruct (regSize _ _ H) as [X A].
 split;[lia|]. apply (Frame.compute _ _ H 107995 7 13 403
  (VExprBinOp VBinSub (RV.lit 7 64) (node 249677)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. rewrite A.
 change (value 7 (Z.land (((64 mod 2^7-size st mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))=value 7 (64-size st)).
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X) by lia.
 replace (64 mod 2^7) with 64 by reflexivity. rewrite Z.mod_small by lia. reflexivity.
Qed.
Lemma allowed:size st<=64 -> flag st 108053=true -> NpcDeepJalIbRank.count st 8<=64-size st.
Proof.
 intros B Y. pose proof (sums _ _ H 8 incoming ltac:(exact (Nat.le_refl 8)) NpcDeepJalIbAgePush.pins) as X.
 change (good d st 4 (node 107961) (NpcDeepJalIbRank.count st 8)) in X.
 destruct X as [R V].
 pose proof (join_value d st 3 4 (RV.lit 3 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl V) as J.
 unfold parts in J. rewrite (Z.mod_small _ _ R) in J.
 change (ev d st (join 7 4 (RV.lit 3 0) (node 107961))=value 7 (NpcDeepJalIbRank.count st 8)) in J.
 destruct (free B) as [F T].
 assert (P:PhysicalGuard.read d st 108013 (NpcDeepJalIbRank.count st 8 <=? 64-size st)).
 { apply (Frame.compute _ _ H 108013 1 358 429
    (VExprBinOp VBinLe (join 7 4 (RV.lit 3 0) (node 107961)) (node 107995)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite J,T.
   set (x:=NpcDeepJalIbRank.count st 8) in *.
   change (value 1 (Z.land ((Z.b2z ((x mod 2^7)<=?((64-size st) mod 2^7)) mod 2) mod 2) 1)=value 1 (Z.b2z (x<=?64-size st))).
   rewrite (Z.mod_small x (2^7) ltac:(lia)),(Z.mod_small _ _ F).
   destruct (x<=?_);reflexivity. }
 pose proof (CsrIrq.land _ _ H 108053 359 240 108045 108013 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 108045 95 590 ltac:(vm_compute;auto)) P) as D.
 rewrite (ReadRoute.bit_value _ _ _ _ D),andb_true_iff,Z.leb_le in Y. tauto.
Qed.
Lemma bound:size st<=64 -> size st+push st<=64.
Proof.
 intro B. unfold push. destruct (flag _ _) eqn:Y;[pose proof (allowed B Y)|];lia.
Qed.
Lemma advance:size st<=64 -> depth st=size st+push st-pop st /\ depth st<=64.
Proof.
 intro B. pose proof (bound B). pose proof (fits _ _ H). unfold depth. rewrite Z.mod_small by lia;lia.
Qed.
End Net.
Theorem cap init env s j:DutTrace.legal init env s (S j) -> size (cycle s (S j))<=64.
Proof.
 induction j as [|j IH];intro L;pose proof (transition _ _ _ _ L) as (_&_&V).
 - rewrite V,(begin_reset _ _ _ _ L). cbn;lia.
 - pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
   rewrite V. destruct (_ && _);[exact (proj2 (advance _ _ H (IH P)))|lia].
Qed.
End NpcDeepJalIbAgeCapacity.
