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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutReadRoute HumaDutStqWrite HumaDutStqStaBare HumaDutStqStaRequest
 HumaDutStqStaResult.
Import StqStaRequest StqStaBare.

From Huma Require Import HumaDutNpcDeepStaTlbMode.
Import NpcDeepStaTlbMode.

Import HumaNative.

From Huma Require Import HumaDutNpcDeepStaTlbPack HumaDutNpcDeepStaTlbLane.
Import NpcDeepStaTlbPack.

From Huma Require Import HumaDutNpcDeepStaTlbReply HumaDutNpcDeepStaTlbPort.
Import NpcDeepStaTlbLane NpcDeepStaTlbPort.

From Huma Require Import HumaDutNpcDeepStaTlbConsumed HumaDutPtwNextDport HumaDutPtwNextAligned HumaDutArbKill HumaDutPtwNext.
Module NpcDeepStaTlbChannel.
Import NpcDeepStaTlbConsumed.
Definition channel i:=nth (4+i)%nat PtwDport.channels (PtwDport.Port idle idle idle idle idle idle idle).
Definition live i:=if Nat.eqb i 0 then L 161786 104 623 else if Nat.eqb i 1 then L 193915 104 624 else L 204295 104 626.
Definition refill i:=if Nat.eqb i 0 then L 92665 795 187 else if Nat.eqb i 1 then L 93206 802 352 else L 93930 806 562.
Definition record st i:=word st (id (PtwDport.result (channel i))).
Lemma links i:(i<3)%nat ->
 let c:=channel i in
 In c PtwDport.channels /\ atwidth (ln (active (tr (path_at i)))) 1 /\
 drives (live i) 1 (VExprUniOp VUniNot (node 93919)) /\
 drives (PtwDport.enabled c) 1 (la (op (ln (active (tr (path_at i))))) (op (live i))) /\
 atwidth (refill i) 1 /\ atwidth (consumed i) 1 /\
 drives (PtwDport.bypass c) 1 (VExprBinOp VBinLOr (op (refill i)) (op (consumed i))).
Proof.
 intro I. split.
 - apply nth_In. change (4+i<7)%nat. lia.
 - destruct i as [|[|[|i]]];try lia;vm_compute;repeat constructor;discriminate.
Qed.
Lemma enabled d st i:observed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 flag st (id (PtwDport.enabled (channel i)))=true.
Proof.
 intros H I V M. destruct (links _ I) as (_&A&D&B&_).
 destruct (NpcDeepStaTlbMode.control _ _ _ H (NpcDeepStaTlbReply.member _ I) V) as [T _].
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ D (StqWrite.flagbit _ _ H bare (proj1 StqStaBare.checked))) as E.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ A) E)).
 change (flag st (id (ln (active (tr (path_at i)))) )=true) in T.
 rewrite T,(StqStaResult.bare_eq _ _ H),(privilege _ _ H),M. reflexivity.
Qed.
Theorem direct d st i:observed d st -> routed d st -> (i<3)%nat ->
 NpcDeepStaTlbMode.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false -> cached st i=false ->
 record st i=PtwAligned.packet st false.
Proof.
 intros H U I V M K. destruct (links _ I) as (T&_&_&_&A&B&D).
 unfold record. rewrite (PtwDport.drive _ _ _ H U T (enabled _ _ _ H I V M)).
 unfold PtwDport.payload.
 rewrite (ReadRoute.bit_value _ _ _ _ (PtwNext.lor _ _ H _ _ _ _ _ _ _ D
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ B))),(seen _ _ _ H U I V M K),orb_true_r. reflexivity.
Qed.
End NpcDeepStaTlbChannel.
