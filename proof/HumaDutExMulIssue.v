From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMulMask HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
Module ExMulIssue.
Import ExMulMask ExMulResult StatusBits.
Definition chosen k s t f := width t = 257 /\ width f = 257 /\ valid t /\ valid f /\
  atwidth k 257 /\ atwidth s 1 /\ drives k 257 (VExprCond (op s) (expr t) (expr f)).
Lemma select d st k s t f : observed d st -> chosen k s t f ->
  flag st (id s) = true -> word st (id k) = data st t.
Proof.
  intros H (U & V & X & Y & A & B & T) N.
  pose proof (payload _ _ H _ X) as P. rewrite U in P.
  pose proof (payload _ _ H _ Y) as Q. rewrite V in Q.
  pose proof (tap_bit _ _ H _ _ _ B) as M. rewrite N in M.
  exact (ExMulWinner.read_word _ _ H _ _ _ A
    (LoadLogic.mux _ _ H _ _ _ 257 _ _ _ _ _ _ T ltac:(lia) M P Q)).
Qed.
Definition packet257 h x y u :=
  parts h (parts (parts (parts (field u 158 7) x 7 32) (parts y 0 32 3) 39 35)
    (parts (parts (field u 131 6) (field u 125 3) 6 3)
      (parts (field u 38 82) (field u 0 26) 82 26) 9 108) 74 117) 66 191.
Definition fields v x y u :=
  field v 184 7 = field u 158 7 /\ field v 152 32 = x /\ field v 120 32 = y /\
  field v 102 3 = field u 114 3 /\ field v 105 1 = field u 117 1.
Lemma projection h x y u : 0<=x<2^32 -> 0<=y<2^32 -> fields (packet257 h x y u) x y u.
Proof.
  intros X Y. unfold fields,packet257. repeat split; apply field_ext;try lia;try (apply range_field;lia);
    intros i I;
    repeat (rewrite part_bit by lia;
      match goal with |- context [ ?a <? ?b ] => destruct (a <? b) eqn:D;
        [apply Z.ltb_lt in D|apply Z.ltb_ge in D];try lia;clear D end);
    try rewrite !field_bit by lia;f_equal;lia.
Qed.
Definition fresh0 := (Cat (Cat (Cat (pin 129207 419 811 32) (pin 129211 416 424 1)) (Cat (pin 129221 416 425 1) (pin 129231 415 30 32))) (Cat (Cat (Cat (sub 16304 395 28 165 158 7) (pin 333944 650 789 32)) (Cat (pin 332044 650 807 32) (Lit 3 0))) (Cat (Cat (sub 16304 395 28 165 131 6) (sub 16304 395 28 165 125 3)) (Cat (sub 16304 395 28 165 38 82) (sub 16304 395 28 165 0 26))))).
Definition previous0 := (Cat (Cat (Cat (Cat (pin 236257 849 285 32) (pin 236249 849 277 1)) (Cat (pin 236247 849 275 1) (pin 236248 849 276 32))) (Cat (Cat (Cat (pin 236242 849 270 7) (pin 236262 849 290 32)) (Cat (pin 236264 849 292 32) (pin 236243 849 271 1))) (Cat (Cat (pin 236244 849 272 1) (pin 236245 849 273 1)) (Cat (pin 236246 849 274 6) (pin 236253 849 281 1))))) (Cat (Cat (Cat (Cat (pin 236241 849 269 1) (pin 236260 849 288 1)) (Cat (pin 236261 849 289 1) (pin 236263 849 291 1))) (Cat (Cat (pin 236254 849 282 1) (pin 236250 849 278 3)) (Cat (pin 236251 849 279 7) (pin 236252 849 280 32)))) (Cat (Cat (Cat (pin 236239 849 267 5) (pin 236240 849 268 32)) (Cat (pin 236259 849 287 7) (pin 236266 849 294 6))) (Cat (Cat (pin 236265 849 293 1) (pin 236255 849 283 6)) (Cat (pin 236258 849 286 1) (pin 236256 849 284 5)))))).
Lemma chosen0 : chosen (L 52745 651 524) (L 52741 509 439) fresh0 previous0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma issue0 d st : observed d st -> flag st 52741 = true ->
  fields (word st 52745) (word st 333944) (word st 332044) (word st 16304).
Proof.
  intros H M. pose proof (select _ _ _ _ _ _ H chosen0 M) as S.
  change (word st 52745 = packet257 (data st (match fresh0 with Cat a _ => a | a => a end))
    (word st 333944) (word st 332044) (word st 16304)) in S.
  rewrite S. apply projection.
  - exact (proj1 (PhysicalPc.get _ _ H 333944 32 650 789 ltac:(vm_compute;auto))).
  - exact (proj1 (PhysicalPc.get _ _ H 332044 32 650 807 ltac:(vm_compute;auto))).
Qed.
Definition fresh2 := (Cat (Cat (Cat (pin 129386 456 449 32) (pin 129409 452 643 1)) (Cat (pin 129424 452 644 1) (pin 129436 451 603 32))) (Cat (Cat (Cat (sub 16623 439 474 165 158 7) (pin 333694 650 791 32)) (Cat (pin 331898 650 809 32) (Lit 3 0))) (Cat (Cat (sub 16623 439 474 165 131 6) (sub 16623 439 474 165 125 3)) (Cat (sub 16623 439 474 165 38 82) (sub 16623 439 474 165 0 26))))).
Definition previous2 := (Cat (Cat (Cat (Cat (pin 236779 849 807 32) (pin 236771 849 799 1)) (Cat (pin 236769 849 797 1) (pin 236770 849 798 32))) (Cat (Cat (Cat (pin 236764 849 792 7) (pin 236784 849 812 32)) (Cat (pin 236786 849 814 32) (pin 236765 849 793 1))) (Cat (Cat (pin 236766 849 794 1) (pin 236767 849 795 1)) (Cat (pin 236768 849 796 6) (pin 236775 849 803 1))))) (Cat (Cat (Cat (Cat (pin 236763 849 791 1) (pin 236782 849 810 1)) (Cat (pin 236783 849 811 1) (pin 236785 849 813 1))) (Cat (Cat (pin 236776 849 804 1) (pin 236772 849 800 3)) (Cat (pin 236773 849 801 7) (pin 236774 849 802 32)))) (Cat (Cat (Cat (pin 236761 849 789 5) (pin 236762 849 790 32)) (Cat (pin 236781 849 809 7) (pin 236788 849 816 6))) (Cat (Cat (pin 236787 849 815 1) (pin 236777 849 805 6)) (Cat (pin 236780 849 808 1) (pin 236778 849 806 5)))))).
Lemma chosen2 : chosen (L 52832 651 529) (L 52828 509 1070) fresh2 previous2.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma issue2 d st : observed d st -> flag st 52828 = true ->
  fields (word st 52832) (word st 333694) (word st 331898) (word st 16623).
Proof.
  intros H M. pose proof (select _ _ _ _ _ _ H chosen2 M) as S.
  change (word st 52832 = packet257 (data st (match fresh2 with Cat a _ => a | a => a end))
    (word st 333694) (word st 331898) (word st 16623)) in S.
  rewrite S. apply projection.
  - exact (proj1 (PhysicalPc.get _ _ H 333694 32 650 791 ltac:(vm_compute;auto))).
  - exact (proj1 (PhysicalPc.get _ _ H 331898 32 650 809 ltac:(vm_compute;auto))).
Qed.
End ExMulIssue.
