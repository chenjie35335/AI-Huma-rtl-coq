From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutCapture HumaDutExLoadResponse HumaDutMatchDecodeBus.

From Huma Require Import HumaDutPipelineRetryCause.

From Huma Require Import HumaDutPipelineFillQueue.
Import PipelineFillQueue.

From Huma Require Import HumaDutPipelineFillAxiPins.
Import PipelineFillAxiPins.
Module PipelineFillAxi.
Definition size st:=word st 268491.
Definition incoming st:=flag st 268644.
Lemma age_read d st:observed d st -> PhysicalGuard.read d st (id age) (negb (size st=?0)).
Proof.
 intro H. destruct response_path as (Q&R&A&B&C&D&E&_).
 assert (Z0:PhysicalGuard.read d st (id zero) false) by
   (apply (Frame.compute _ _ H _ _ _ _ _ _ A);reflexivity).
 pose proof (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ R) Z0) as P.
 rewrite andb_false_r in P.
 pose proof (PipelineRetryCause.invert _ _ H _ _ _ C P) as G.
 assert (Y:PhysicalGuard.read d st (id live) (negb (size st=?0))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   destruct (PhysicalPc.get _ _ H _ _ _ _ Q) as [X V].
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in V. rewrite V.
   change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (size st mod 2^2=?0)))))=value 1 (Z.b2z (negb (size st=?0)))).
   change (0<=size st<2^2) in X. rewrite (Z.mod_small _ _ X). destruct (size st=?0);reflexivity. }
 pose proof (logical _ _ H _ _ _ _ _ E Y G) as L. rewrite andb_true_r in L. exact L.
Qed.
Lemma empty init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 response (fst(s(S j)))=false -> size (fst(s j))=0.
Proof.
 intros L P F. destruct response_path as (_&_&_&_&_&_&_&X&Y&M&K).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [V W]]. pose proof (Capture.capture _ _ _ V W _ _ _ K) as A.
 change (word (fst(s(S j))) 268492=word (fst(s j)) (id rff)) in A.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 rewrite (MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H R M ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y))),P,
  (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) Y (age_read _ _ H) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ X)) in A.
 destruct (size (fst(s j))=?0) eqn:E;[exact (proj1 (Z.eqb_eq _ _) E)|].
 unfold response,flag in F. rewrite A in F. discriminate F.
Qed.
Lemma enqueue init env s j:DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 response (fst(s j))=false -> size (fst(s j))=0 -> incoming (fst(s j))=true ->
 size (fst(s(S j)))=1.
Proof.
 intros L P F Q X. destruct queue_path as (A&B&C&D&E&V&K&G&T&Y&Z0).
 destruct response_path as (R&W&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [O U]]. pose proof (Capture.capture _ _ _ O U _ _ _ Z0) as M.
 change (size (fst(s(S j)))=word (fst(s j)) (id qff)) in M.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H J]].
 assert (Y0:PhysicalGuard.read d (fst(s j)) (id room) true).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ C).
   destruct (PhysicalPc.get _ _ H _ _ _ _ R) as [_ S0].
   change (rd d (fst(s j)) (id queue)=value 2 (size (fst(s j)))) in S0. rewrite Q in S0.
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in S0. rewrite S0. reflexivity. }
 pose proof (logical _ _ H _ _ _ _ _ D (PipelineRetryCause.invert _ _ H _ _ _ B (tap_bit _ _ H _ _ _ W)) Y0) as C0.
 pose proof (logical _ _ H _ _ _ _ _ E (tap_bit _ _ H _ _ _ A) C0) as E0.
 change (flag (fst(s j)) (id resp)=false) in F. change (flag (fst(s j)) (id llc)=true) in X.
 rewrite F,X in E0.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) K (age_read _ _ H)
  (PhysicalPc.get _ _ H _ _ _ _ V) (PhysicalPc.get _ _ H _ _ _ _ R)) as J0.
 change (word (fst(s j)) (id kept)=if negb (size (fst(s j))=?0) then word (fst(s j)) (id prev) else size (fst(s j))) in J0.
 rewrite Q in J0. change (word (fst(s j)) (id kept)=0) in J0.
 assert (B1:word (fst(s j)) (id bump)=1).
 { apply (ExLoadMux.write _ _ H _ _ _ (width_of _ _ _ G)). apply (Frame.compute _ _ H _ _ _ _ _ _ G).
   destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K)) as [_ S0]. rewrite J0 in S0.
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr sfbits]. unfold rd in S0. rewrite S0. reflexivity. }
 rewrite M,(MatchDecodeBus.mask _ _ _ _ _ _ _ _ _ H J Y ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ T))),P,
  (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) T E0 (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ G))
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ K))). exact B1.
Qed.
Theorem quiet init env s j:DutTrace.legal init env s (S(S j)) ->
 MatchDecodeBus.powered (env j)=true -> MatchDecodeBus.powered (env (S j))=true ->
 response (fst(s j))=false -> response (fst(s(S j)))=false -> response (fst(s(S(S j))))=false ->
 incoming (fst(s j))=false.
Proof.
 intros L P R A B C. destruct (incoming (fst(s j))) eqn:K;[|reflexivity].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 pose proof (enqueue _ _ _ _ M P A (empty _ _ _ _ M P B) K) as X.
 rewrite (empty _ _ _ _ L R C) in X. discriminate X.
Qed.
End PipelineFillAxi.
