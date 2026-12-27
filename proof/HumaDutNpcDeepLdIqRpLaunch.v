From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutPipelineRpPins.
From Huma Require Import HumaDutNpcDeepLdCuts.
From Huma Require Import HumaDutNpcDeepLdIqRpBits HumaDutNpcDeepLdIqRpSelo HumaDutStqFastTypeScGrow
 HumaDutExLoadBits HumaDutNpcDeepLdFlush HumaDutLdOwnerRead HumaDutNpcDeepLdState HumaDutNpcDeepLdGate.
Module NpcDeepLdIqRpLaunch.
Import PipelineRpPins NpcDeepLdIqRpSelo NpcDeepLdIqRpBits StqFastTypeScGrow.
Definition rotated i:=nth i [(L 157528 339 185);(L 157530 528 140);(L 157533 539 865);(L 157537 569 369)] (L 0 0 0).
Definition total i:=nth i [(L 331956 520 230);(L 331954 538 296);(L 331952 567 128);(L 331950 575 331)] (L 0 0 0).
Definition added i:=nth i [(L 0 0 0);(L 157531 532 939);(L 157534 543 56);(L 157538 571 1137)] (L 0 0 0).
Definition signal_in i:=low (rotated i) 128 64.
Lemma links i:(i<4)%nat -> atwidth (result i) 64 /\ atwidth (taken i) 1 /\
 drives (rotated i) 128 (VExprBinOp VBinShr (join 128 64 (op (result i)) (op (result i))) (node 157536)).
Proof. intro I. do 4 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma plus i:(S i<4)%nat -> atwidth (total i) 64 /\
 drives (added (S i)) 64 (ExLoadBits.either (op (total i)) (signal_in (S i))) /\
 drives (total (S i)) 64 (VExprCond (op (taken (S i))) (op (added (S i))) (op (total i))).
Proof. intro I. do 3 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable q:Z.
Hypothesis Q:0<=q<64.
Definition contribution i:=bit_at st ((q+NpcDeepLdCuts.rot st) mod 64) (result i).
Lemma port i:(i<4)%nat -> sample d st q (signal_in i) (contribution i).
Proof. intro I. destruct (links i I) as [W [_ D]]. exact (shifted d st H q Q _ _ D W). Qed.
Lemma first : bit_at st q (total O)=
 (if flag st (id (taken O)) then contribution O else false).
Proof.
 exact (choice d st H q (total O) (taken O) (signal_in O) (RV.lit 64 0) _ _ ltac:(vm_compute;reflexivity)
   (proj1 (proj2 (links O ltac:(lia)))) (port O ltac:(lia)) (empty d st q)).
Qed.
Lemma more i:(S i<4)%nat -> bit_at st q (total (S i))=
 (if flag st (id (taken (S i))) then bit_at st q (total i)||contribution (S i) else bit_at st q (total i)).
Proof.
 intro I. destruct (plus i I) as (W&D&G).
 pose proof (NpcDeepLdIqRpBits.left d st H q _ W) as X.
 pose proof (combine d st H q Q _ _ _ _ _ D X (port _ I)) as E.
 rewrite <- E. exact (choice d st H q _ _ _ _ _ _ G (proj1 (proj2 (links _ I)))
  (NpcDeepLdIqRpBits.left d st H q _ (width_of _ _ _ D)) X).
Qed.
Lemma contains k i:(i<=k<4)%nat -> flag st (id (taken i))=true -> contribution i=true ->
 bit_at st q (total k)=true.
Proof.
 intros K A B. induction k as [|k IH].
 - replace i with O in * by lia. rewrite first,A,B. reflexivity.
 - rewrite (more _ (proj2 K)). destruct (Nat.eq_dec i (S k)) as [->|U].
   + rewrite A,B,orb_true_r. reflexivity.
   + rewrite (IH ltac:(lia)). destruct (flag st (id (taken (S k))));reflexivity.
Qed.
End Circuit.
Theorem start init env s k i: DutTrace.legal init env s (S k) -> (i<4)%nat ->
 flag (fst(s k)) (id (taken i))=true ->
 let q:=word (fst(s k)) (id (next_addr i)) in 0<=q<64 /\
 (word (fst(s(S k))) (LdOwnerRead.ff q 24)=0 \/ word (fst(s(S k))) (LdOwnerRead.ff q 24)=2).
Proof.
 intros L I T q. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (chosen_mask _ _ H _ I T) as [Q X]. fold q in Q,X. split;[exact Q|].
 assert (B:NpcDeepLdFlush.replay (fst(s k)) q=true) by (exact (contains _ _ H q Q 3 i ltac:(lia) T X)).
 destruct (NpcDeepLdState.busy (fst(s(S k))) q) eqn:A.
 - right. pose proof (proj2 (NpcDeepLdState.step _ _ _ _ _ L Q A)) as E.
   change (word (fst(s(S k))) (LdOwnerRead.ff q 24)=word (fst(s k)) (id (NpcDeepLdGate.incoming q))) in E.
   rewrite E,(NpcDeepLdFlush.forward _ _ H _ Q). unfold NpcDeepLdFlush.value_in. now rewrite B.
 - left. unfold NpcDeepLdState.busy in A. now rewrite negb_false_iff,Z.eqb_eq in A.
Qed.
End NpcDeepLdIqRpLaunch.
