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

From Huma Require Import HumaDutPtwNextDrobCheck HumaDutPtwNextDrobHistory HumaDutPtwNextDrobStep
 HumaDutRobDoneHead HumaDutGuard HumaDutTrace.

From Huma Require Import HumaDutNpcDeepStaTlbPins.
Module NpcDeepStaTlbRoute.
Import PtwDrobCheck PtwDrobHistory NpcDeepStaTlbPins.
Definition fire st q a:=flag st (id(valid a)) && (pick st 7 (rob a)=?q).
Fixpoint route st q (ls:list lane):option Z:=match ls with
 | []=>None | a::xs=>if fire st q a then Some (destination a) else route st q xs end.
Lemma choose d st q xs as_ cs:observed d st -> 0<=q<128 ->
 Forall (fun a=>atwidth (valid a) 1 /\ proper 7 (rob a)) as_ ->
 check_at (cache cells pages) q xs as_ cs=true ->
 PtwDrobStep.accepted st xs=route st q as_.
Proof.
 intros H Q. revert as_ cs. induction xs as [|x xt IH];intros [|a at_] [|c ct] F C;
   try discriminate;[reflexivity|].
 inversion F as [|? ? [V T] Fs];subst.
 cbn [check_at] in C. rewrite !andb_true_iff,Z.eqb_eq in C. destruct C as [[[D R] G] W].
 pose proof (RobHead.test _ _ H _ _ _ 7 _ _ T ltac:(lia) Q (gate_ok _ _ _ R)) as A.
 pose proof (ReadZero.logical _ _ H _ _ _ (flag st (id(valid a))) (pick st 7 (rob a)=?q) (gate_ok _ _ _ G) (tap_bit _ _ H _ _ _ V) A) as B.
 assert (E:flag st (id(enable x))=fire st q a).
 { change (PhysicalGuard.read d st (id(enable x)) (fire st q a)) in B.
   unfold flag,word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ B)). destruct (fire st q a);reflexivity. }
 cbn [PtwDrobStep.accepted route]. rewrite E,D,(IH _ _ Fs W). reflexivity.
Qed.
Theorem selected_at init env s j q:DutTrace.legal init env s j -> 0<=q<128 ->
 selected (fst(s j)) q=route (fst(s j)) q lanes.
Proof.
 intros L Q. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (choose _ _ _ _ _ _ H Q ready (verified _ Q)).
Qed.
End NpcDeepStaTlbRoute.
