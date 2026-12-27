From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect.
Import Frame NativeStore Select.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutLoadDecode.
Import LoadLogic.

From Huma Require Import HumaDutPc. Import PhysicalPc.

From Huma Require Import HumaDutUData.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect.

From Huma Require Import HumaDutNpcDeepStaTlbDispDecode HumaDutNpcNextDirect HumaDutMatchExtract HumaDutStatusBits.
Module NpcDeepStaTlbDispOffset.
Import NpcDeepStaTlbDispDecode NpcNextDirect.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Let x := word st 209152.
Lemma extracted : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 LoadDecode.store st=true -> G 32 UMux.simm (displacement x).
Proof.
 intros A E K.
  pose proof (decode_eq _ _ H 209169 198%nat 102%nat 8227 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209169.
  pose proof (decode_eq _ _ H 209176 198%nat 103%nat 4131 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209176.
  pose proof (decode_eq _ _ H 209190 198%nat 104%nat 35 ltac:(vm_compute;reflexivity) ltac:(lia)) as X209190.
 pose proof (LoadLogic.mux d st H 210933 217 137 7 209190 (part 25 7) (RV.lit 7 0) _ _ 0
  ltac:(vm_compute;reflexivity) ltac:(lia) X209190 (slice d st H 25 7 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(split;[lia|reflexivity])) as X210933.
 pose proof (LoadLogic.mux d st H 210946 221 657 7 209176 (part 25 7) (node 210933) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209176 (slice d st H 25 7 ltac:(lia) ltac:(lia) ltac:(lia)) X210933) as X210946.
 pose proof (LoadLogic.mux d st H 210957 246 91 7 209169 (part 25 7) (node 210946) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209169 (slice d st H 25 7 ltac:(lia) ltac:(lia) ltac:(lia)) X210946) as X210957.
 assert (A7:G 7 (node 210957) (field x 25 7)).
 { unfold LoadDecode.store in K. destruct (LoadLogic.hit st 8227);[exact X210957|].
   destruct (LoadLogic.hit st 4131);[exact X210957|]. destruct (LoadLogic.hit st 35);[exact X210957|discriminate]. }
 pose proof (UData.pair d st H 210972 210983 210995 7 247 358 250 390 251 336 210957 _
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(lia) A E A7) as U7.
 pose proof (LoadLogic.mux d st H 211009 217 138 5 209190 (part 7 5) (RV.lit 5 0) _ _ 0
  ltac:(vm_compute;reflexivity) ltac:(lia) X209190 (slice d st H 7 5 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(split;[lia|reflexivity])) as X211009.
 pose proof (LoadLogic.mux d st H 211020 221 658 5 209176 (part 7 5) (node 211009) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209176 (slice d st H 7 5 ltac:(lia) ltac:(lia) ltac:(lia)) X211009) as X211020.
 pose proof (LoadLogic.mux d st H 211033 246 92 5 209169 (part 7 5) (node 211020) _ _ _
  ltac:(vm_compute;reflexivity) ltac:(lia) X209169 (slice d st H 7 5 ltac:(lia) ltac:(lia) ltac:(lia)) X211020) as X211033.
 assert (A5:G 5 (node 211033) (field x 7 5)).
 { unfold LoadDecode.store in K. destruct (LoadLogic.hit st 8227);[exact X211033|].
   destruct (LoadLogic.hit st 4131);[exact X211033|]. destruct (LoadLogic.hit st 35);[exact X211033|discriminate]. }
 pose proof (UData.pair d st H 211047 211058 211072 5 247 359 250 391 251 337 211033 _
   ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
   ltac:(lia) A E A5) as U5.
 set (z:=field x 25 7) in *.
 pose proof U7 as U.
  assert (Y:G 20 (node 211095) (ext 20 (bitSlice z 6 7))).
  { split;[unfold ext;destruct (bitSlice z 6 7 =? 0);lia|].
    apply (compute _ _ H 211095 20 266 171 (VExprCond
      (tap_expr 1 (Tap 210995 7 (Some 6) 251 336)) (RV.lit 20 1048575) (RV.lit 20 0)) _
      ltac:(vm_compute;reflexivity)).
    destruct U as [B V].
    pose proof (proj2 (good_tap d st H 1 (Tap 210995 7 (Some 6) 251 336) ltac:(lia)
      ltac:(vm_compute;repeat constructor;discriminate))) as Z0.
    change (rd d st 210995 = value 7 z) in V. rewrite (proj1 (typed _ _ H 251 336 210995 7 ltac:(vm_compute;auto))) in V.
    change (ev d st (tap_expr 1 (Tap 210995 7 (Some 6) 251 336)) = value 1 (bitSlice (word st 210995) 6 7)) in Z0.
    unfold word in Z0. rewrite V in Z0.
    change (ev d st (tap_expr 1 (Tap 210995 7 (Some 6) 251 336)) = value 1 (bitSlice z 6 7)) in Z0.
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in Z0. rewrite Z0. unfold ext.
    pose proof (bitSlice_bounds 6 7 z) as P. change (0<=bitSlice z 6 7<2) in P.
    assert (bitSlice z 6 7=0 \/ bitSlice z 6 7=1) as [->| ->] by lia;reflexivity. }
 pose proof (join_ok d st 7 5 _ _ _ _ ltac:(lia) ltac:(lia) U7 U5) as T.
 pose proof (join_ok d st 20 12 _ _ _ _ ltac:(lia) ltac:(lia) Y T) as J.
 assert (B:bitSlice z 6 7=StatusBits.field x 31 1) by exact (MatchExtract.nested x 25 7 6 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
 rewrite B in J. exact J.
Qed.
End Run.
End NpcDeepStaTlbDispOffset.
