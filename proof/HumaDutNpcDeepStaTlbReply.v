From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutTrace HumaDutExLoadMux HumaDutStqStaRequest HumaDutStqStaResult.
Import StqStaRequest.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbMux HumaDutNpcDeepStaTlbLane.
Module NpcDeepStaTlbReply.
Import NpcDeepStaTlbMux NpcDeepStaTlbLane.
Lemma member i:(i<3)%nat -> port (path_at i).
Proof. destruct i as [|[|[|i]]];intro I;try lia;unfold port;cbn [path_at Nat.eqb];auto. Qed.
Definition selected st i:=word st (id (result (wires i))).
Lemma accepted d st i:observed d st -> routed d st -> (i<3)%nat ->
 valid st (path_at i) -> direct st=false ->
 let r:=wires i in
 flag st (id (off r))=false /\ flag st (id (noncanon r))=false /\
 pick st 1 (t (code r) 2 0)=1 /\ addr st (path_at i)=selected st i.
Proof.
 intros H U I V M. cbv zeta.
 destruct (checked _ I) as (B&Q&W&C&N&A&T&O&X&[Y Y0]&Z0&P&G&D&F&K).
 destruct (control _ _ _ H (member _ I) V) as (_&E&R).
 assert (L:flag st (id (off (wires i)))=false) by (rewrite B;exact (eq_trans R M)).
 assert (E0:flag st (id (ok (wires i)))=true) by (rewrite Q;exact E).
 pose proof (low _ _ H _ _ _ O A (width_of _ _ _ X) E0) as J.
 unfold flag in J. rewrite (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 1 _ ltac:(lia) X
   (tap_bit _ _ H _ _ _ C) ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y))),L,
   (pass _ _ H U 1 _ _ _ _ ltac:(lia) (conj Y Y0) C (width_of _ _ _ Z0) L),
   (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ 0 _ ltac:(lia) Z0 (tap_bit _ _ H _ _ _ N)
      ltac:(split;[lia|reflexivity]) (Bus.good_tap _ _ H 1 _ ltac:(lia) P)) in J.
 destruct (flag st (id (noncanon (wires i)))) eqn:N0;[discriminate J|].
 split;[exact L|]. split;[reflexivity|]. split;[exact (proj1 (Z.eqb_eq _ _) J)|].
 unfold addr. rewrite <-W,(pass _ _ H U 32 _ _ _ _ ltac:(lia) G C (width_of _ _ _ D) L),
  (zero _ _ H 32 _ _ _ ltac:(lia) D N (width_of _ _ _ (proj1 F)) N0),
  (pass _ _ H U 32 _ _ _ _ ltac:(lia) F C (width_of _ _ _ (proj1 K)) L),
  (pass _ _ H U 32 _ _ _ _ ltac:(lia) K N T N0). reflexivity.
Qed.
Definition resolve (env:nat->State) (s:nat->IFF) k i:=if direct (fst(s k)) then request_at env s k (path_at i) else selected (fst(s k)) i.
Theorem returned init env s k q p:DutTrace.legal init env s k ->
 StqStaResult.returned env s k q=Some p ->
 exists i,(i<3)%nat /\ StqStaResult.grant (fst(s k)) q=Some (path_at i) /\ valid (fst(s k)) (path_at i) /\
 p=resolve env s k i.
Proof.
 intros L V. destruct (issued _ _ _ _ _ _ L V) as (a&A&G&Y&Z0&D).
 assert (I:exists i,(i<3)%nat /\ a=path_at i).
 { destruct A as [->|[->| ->]];[exists 0%nat|exists 1%nat|exists 2%nat];split;[lia|reflexivity|lia|reflexivity|lia|reflexivity]. }
 destruct I as [i [I ->]]. exists i. split;[exact I|]. split;[exact G|]. split;[exact Y|].
 unfold resolve. rewrite D. destruct (direct (fst(s k))) eqn:M;[reflexivity|].
 destruct (ExLoadMux.frame _ _ _ _ L) as [d [H U]]. exact (proj2 (proj2 (proj2 (accepted _ _ _ H U I Y M)))).
Qed.
End NpcDeepStaTlbReply.
