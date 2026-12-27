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

From Huma Require Import HumaDutPc.
Import Bus Select.
From Huma Require Import HumaDutCapture HumaDutEdge.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutMatchFront HumaDutMatchDecodeBus.
Import MatchFront.

Import MatchDecodeBus.

From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
Module NpcDeepJalIbAgeNext.
Definition head st:=word st 249998.
Definition tail st:=word st 249999.
Definition clear st:=flag st 108109.
Definition depth st:=(size st+push st-pop st) mod 128.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma sum w k p n a b x y (plus:bool) : w=6 \/ w=7 ->
 row_at cells p n=Some (assignment k w (VExprBinOp (if plus then VBinAdd else VBinSub) (node a)
   (join w 4 (RV.lit (w-4) 0) (node b)))) ->
 good d st w (node a) x -> good d st 4 (node b) y ->
 good d st w (node k) ((if plus then x+y else x-y) mod 2^w).
Proof.
 intros W T [X A] [Y B]. split;[apply Z.mod_pos_bound;destruct W as [-> | ->];lia|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T).
 assert (V:ev d st (join w 4 (RV.lit (w-4) 0) (node b))=value w y).
 { pose proof (join_value d st (w-4) 4 (RV.lit (w-4) 0) _ 0 _ ltac:(lia) ltac:(lia) eq_refl B) as P.
   replace (w-4+4) with w in P by lia. unfold parts in P. rewrite (Z.mod_small _ _ Y) in P.
   destruct W as [-> | ->];exact P. }
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,V.
 destruct plus;destruct W as [-> | ->];
 [change (value 6 (Z.land (((x mod 2^6+y mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((x+y) mod 2^6))
 |change (value 7 (Z.land (((x mod 2^7+y mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))=value 7 ((x+y) mod 2^7))
 |change (value 6 (Z.land (((x mod 2^6-y mod 2^6) mod 2^6) mod 2^6) (Z.ones 6))=value 6 ((x-y) mod 2^6))
 |change (value 7 (Z.land (((x mod 2^7-y mod 2^7) mod 2^7) mod 2^7) (Z.ones 7))=value 7 ((x-y) mod 2^7))];
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small y) by lia;reflexivity.
Qed.
Lemma updates:
 good d st 6 (node 125042) ((head st+pop st) mod 64) /\
 good d st 6 (node 125052) ((tail st+push st) mod 64) /\
 good d st 7 (node 125060) (depth st).
Proof.
 pose proof (PhysicalPc.get _ _ H 249998 6 858 455 ltac:(vm_compute;auto)) as A.
 pose proof (PhysicalPc.get _ _ H 249999 6 858 456 ltac:(vm_compute;auto)) as B.
 pose proof (amount _ _ H) as C. pose proof (input_val _ _ H) as D.
 split;[exact (sum 6 125042 754 39 _ _ _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) A C)|].
 split;[exact (sum 6 125052 364 3 _ _ _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) B D)|].
 pose proof (sum 7 125056 364 4 _ _ _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) (regSize _ _ H) D) as Q.
 pose proof (sum 7 125060 754 40 _ _ _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) Q C) as R.
 cbn iota in R. rewrite Zminus_mod_idemp_l in R by lia. exact R.
Qed.
Lemma store w k p n a r u v x b : 0<w ->
 row_at cells p n=Some (assignment k w (VExprCond (node 108109) (RV.lit w 0) (node a))) ->
 row_at cells u v=Some (assignment r w (VExprCond (node 2) (node k) (RV.lit w 0))) ->
 PhysicalGuard.read d st 2 b -> good d st w (node a) x ->
 word st r=if b && negb (clear st) then x else 0.
Proof.
 intros W A B R U.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ 0 _ A W (tap_bit _ _ H 108109 288 75 ltac:(vm_compute;auto))
   ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]) U) as X.
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H R B W X). unfold clear. destruct b,(flag st 108109);reflexivity.
Qed.
End Net.
Theorem transition init env s j:DutTrace.legal init env s (S j) ->
 let st:=cycle s j in let nxt:=cycle s (S j) in
 let run:=powered (env j) && negb (clear st) in
 head nxt=(if run then (head st+pop st) mod 64 else 0) /\
 tail nxt=(if run then (tail st+push st) mod 64 else 0) /\
 size nxt=(if run then depth st else 0).
Proof.
 intros L st nxt.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H B]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [G Y]].
 destruct (updates _ _ H) as (A&C&D).
 split.
 - refine (eq_trans _ (store _ _ H 6 332697 756 260 125042 332274 763 167 _ _ ltac:(lia)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B A)).
   exact (Capture.capture _ _ _ G Y 6 (Tap 249998 6 None 858 455) (Tap 332274 6 None 763 167)
    ltac:(vm_compute;repeat constructor;discriminate)).
 - split.
   + refine (eq_trans _ (store _ _ H 6 332696 375 36 125052 332273 378 479 _ _ ltac:(lia)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B C)).
     exact (Capture.capture _ _ _ G Y 6 (Tap 249999 6 None 858 456) (Tap 332273 6 None 378 479)
      ltac:(vm_compute;repeat constructor;discriminate)).
   + refine (eq_trans _ (store _ _ H 7 332695 756 261 125060 332271 763 168 _ _ ltac:(lia)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) B D)).
     exact (Capture.capture _ _ _ G Y 7 (Tap 249677 7 None 858 134) (Tap 332271 7 None 763 168)
      ltac:(vm_compute;repeat constructor;discriminate)).
Qed.
End NpcDeepJalIbAgeNext.
