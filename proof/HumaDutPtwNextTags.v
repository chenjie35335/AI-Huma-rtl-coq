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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextOwner.
Import PtwInflight.
Module PtwTags.
Definition d_v := Bank
  (L 271558 874 306)  (L 328619 808 809)  (L 328611 808 526)
  (L 381162 8 566)  (L 328610 808 237)  (L 328603 808 79)
  (L 177412 807 403)  (L 328602 807 440)
  (L 381158 8 562)  (L 381157 8 561).
Definition d_r := Bank
  (L 271557 874 305)  (L 328618 808 810)  (L 328609 808 527)
  (L 381161 8 565)  (L 328608 808 238)  (L 328601 808 80)
  (L 177413 807 404)  (L 328600 807 441)
  (L 381156 8 560)  (L 381155 8 559).
Definition i_v := Bank
  (L 271567 874 315)  (L 328538 417 259)  (L 328530 416 8)
  (L 381125 8 529)  (L 328529 413 91)  (L 328521 406 704)
  (L 177431 400 31)  (L 328520 403 407)
  (L 381121 8 525)  (L 381120 8 524).
Definition i_r := Bank
  (L 271566 874 314)  (L 328537 417 260)  (L 328528 416 9)
  (L 381124 8 528)  (L 328527 413 92)  (L 328519 406 705)
  (L 177432 400 32)  (L 328518 403 408)
  (L 381119 8 523)  (L 381118 8 522).
Definition vreg (b:bool) := if b then i_v else d_v.
Definition rreg (b:bool) := if b then i_r else d_r.
Definition stored_v st b := word st (id (flop (vreg b))).
Definition stored_r st b := word st (id (flop (rreg b))).
Definition valid_bank f := circuit f 20 /\ atwidth (src f) 20.
Lemma cert b : valid_bank (vreg b) /\ valid_bank (rreg b).
Proof. destruct b;vm_compute;repeat split. Qed.

Lemma write_bank start env snaps j f :
  DutTrace.legal start env snaps (S j) -> valid_bank f ->
  word (fst (snaps (S j))) (id (flop f)) =
    if flag (env j) reset_n_id then word (fst (snaps j)) (id (src f)) else 0.
Proof.
  intros L [C S0]. set (st:=fst (snaps j)). set (en:=flag (env j) reset_n_id).
  destruct (DutEdge.at_edge _ _ _ _ L) as [a0 [J D]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [K Q]]].
  assert (U:routed d st).
  { intros g i n T. unfold input_at in T.
    destruct (row_at inputs i n) as [[h w b addr e]|] eqn:E; [|contradiction].
    destruct addr; [contradiction|]. change (h=g) in T. subst g.
    destruct (Q _ _ _ E) as [v [_ X]]. eexists. exact (eq_trans (K _ _ _ E) X). }
  assert (R:rd d st 2 = value 1 (Z.b2z en)).
  { destruct (Q _ _ _ Retire.reset_row) as [v [W V]].
    change (0 <= v < 2) in W. change (sfind 2 (env j) = value 1 v) in V.
    pose proof (K _ _ _ Retire.reset_row) as Z0.
    change (rd d st 2 = sfind 2 (env j)) in Z0.
    unfold en,flag,word,reset_n_id. rewrite Z0,V.
    assert (v=0 \/ v=1) as [-> | ->] by lia;reflexivity. }
  exact (advance d st a0 _ en H U R J D f 20 _ C ltac:(lia) (PhysicalPc.get _ _ H _ _ _ _ S0)).
Qed.
Theorem capture_owner start env snaps j :
  DutTrace.legal start env snaps (S j) -> flag (env j) reset_n_id=true ->
  let st:=fst (snaps j) in let after:=fst (snaps (S j)) in
  stored_v after (owner_i st)=vpn st /\ stored_r after (owner_i st)=root st.
Proof.
  intros L En st after. destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
  destruct (PtwOwner.addresses _ _ H U) as [V R]. fold st in V,R.
  unfold stored_v,stored_r,after.
  rewrite (write_bank _ _ _ _ _ L (proj1 (cert (owner_i st)))),
          (write_bank _ _ _ _ _ L (proj2 (cert (owner_i st)))), En, V,R.
  destruct (owner_i st);split;reflexivity.
Qed.
End PtwTags.
