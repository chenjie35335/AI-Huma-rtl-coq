From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextMetadata.
Import SqNextRoutes.
Module SqNextFold.
Section Net.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation G := (good d st 147).
Lemma repeated t b :
  ev d st (tap_expr 1 t) = value 1 (Z.b2z b) ->
  ev d st (stretch t) = value 147 (if b then Z.ones 147 else 0).
Proof.
 intro A.
 pose proof (join_value d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) A A) as B.
 pose proof (join_value d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) B B) as C.
 pose proof (join_value d st 4 4 _ _ _ _ ltac:(lia) ltac:(lia) C C) as D.
 pose proof (join_value d st 8 8 _ _ _ _ ltac:(lia) ltac:(lia) D D) as E.
 pose proof (join_value d st 16 16 _ _ _ _ ltac:(lia) ltac:(lia) E E) as F.
 pose proof (join_value d st 32 32 _ _ _ _ ltac:(lia) ltac:(lia) F F) as J.
 pose proof (join_value d st 64 64 _ _ _ _ ltac:(lia) ltac:(lia) J J) as K.
 pose proof (join_value d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) A B) as L.
 pose proof (join_value d st 3 16 _ _ _ _ ltac:(lia) ltac:(lia) L E) as M.
 pose proof (join_value d st 19 128 _ _ _ _ ltac:(lia) ltac:(lia) M K) as N.
 destruct b;exact N.
Qed.
Lemma gated p e t x b :
 drives p 147 (VExprBinOp VBinBAnd e (stretch t)) ->
 G e x -> ev d st (tap_expr 1 t) = value 1 (Z.b2z b) -> G (ref p) (if b then x else 0).
Proof.
 intros R [X A] T. pose proof (repeated _ _ T) as B.
 split;[destruct b;lia|]. change (ev d st (ref p)) with (rd d st (id p)).
 apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|destruct b;lia|].
 unfold ev in A,B |- *. cbn [evalExpr]. rewrite A,B. destruct b.
 - change (value 147 (Z.land ((x mod 2^147) mod 2^147) (Z.ones 147)) = value 147 x).
   rewrite Z.land_ones by lia. now rewrite !Zmod_mod,(Z.mod_small _ _ X).
 - change (value 147 (Z.land ((x mod 2^147) mod 2^147) 0) = value 147 0).
   now rewrite Z.land_0_r.
Qed.
Lemma merged p a b x y :
 drives p 147 (VExprBinOp VBinBOr a b) -> G a x -> G b y -> G (ref p) (Z.lor x y).
Proof.
 intros R [X A] [Y B].
 assert (P:0<=Z.lor x y<2^147).
 { apply (HumaStoreChecker.bitwise_bounded Z.lor orb _ _ _ Z.lor_spec eq_refl); auto;lia. }
 split;[exact P|]. change (ev d st (ref p)) with (rd d st (id p)).
 apply (compute _ _ H _ _ _ _ _ _ R). apply Pack.resize_same;[lia|exact P|].
 unfold ev in A,B |- *. cbn [evalExpr]. rewrite A,B.
 change (value 147 (Z.lor ((x mod 2^147) mod 2^147) ((y mod 2^147) mod 2^147)) =
   value 147 (Z.lor x y)).
 now rewrite !Zmod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y).
Qed.
Definition mix (xs:nat->Z) (sel:nat->bool) n :=
 fold_right Z.lor 0 (map (fun a => if sel a then xs a else 0) (seq 0 n)).
Lemma extend (xs:nat->Z) (sel:nat->bool) n :
 mix xs sel (S n) = Z.lor (mix xs sel n) (if sel n then xs n else 0).
Proof.
 unfold mix. rewrite seq_S,map_app,fold_right_app,Nat.add_0_l.
 cbn [fold_right map]. rewrite Z.lor_0_r.
 generalize (map (fun a => if sel a then xs a else 0) (seq 0 n)). induction l;cbn [fold_right].
 - now rewrite Z.lor_0_l.
 - now rewrite IHl,Z.lor_assoc.
Qed.
Lemma fold_rows ps data sel n xs flags :
 chain (row_at cells) ps data sel n ->
 (forall j, (j<=n)%nat -> G (data j) (xs j)) ->
 (forall j, (j<=n)%nat -> ev d st (tap_expr 1 (sel j)) = value 1 (Z.b2z (flags j))) ->
 G (ref (rowpin ps n)) (mix xs flags (S n)).
Proof.
 induction n as [|n IH];intros [A B] U V.
 - rewrite extend. change (mix xs flags 0) with 0. rewrite Z.lor_0_l.
   exact (gated _ _ _ _ _ A (U O ltac:(lia)) (V O ltac:(lia))).
 - destruct B as [R C]. rewrite extend. apply (merged _ _ _ _ _ R).
   + apply IH;[exact C|intros;apply U;lia|intros;apply V;lia].
   + exact (gated _ _ _ _ _ A (U (S n) ltac:(lia)) (V (S n) ltac:(lia))).
Qed.
End Net.
End SqNextFold.
