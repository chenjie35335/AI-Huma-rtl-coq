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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
Module RobHead.
Definition hbank := Tap 295628 7 (Some 0) 343 154.
Definition hline := Tap 295628 7 (Some 3) 343 154.
Definition dec w t v := if v =? 0 then VExprUniOp VUniNot (tap_expr w t)
  else VExprBinOp VBinEq (tap_expr w t) (RV.lit w v).
Section Run.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma test k p n w t v :
  proper w t -> 0<w -> 0 <= v < 2^w ->
  row_at cells p n = Some (assignment k 1 (dec w t v)) ->
  B k (pick st w t =? v).
Proof.
  intros T W V A. destruct (good_tap _ _ H w _ W T) as [F Q].
  apply (compute _ _ H _ _ _ _ _ _ A). unfold dec. destruct (v =? 0) eqn:V0;
    unfold ev, RV.resize, RV.cast; cbn [evalExpr]; unfold ev in Q; rewrite Q.
  - apply Z.eqb_eq in V0. subst v.
    change (value 1 (Z.land ((Z.b2z (pick st w t mod 2^w =? 0) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (pick st w t =? 0))).
    rewrite (Z.mod_small _ _ F). destruct (pick st w t =? 0);reflexivity.
  - change (value 1 (Z.land ((Z.b2z (pick st w t mod 2^w =? v mod 2^w) mod 2^1) mod 2^1) 1)
          = value 1 (Z.b2z (pick st w t =? v))).
    rewrite (Z.mod_small _ _ F),(Z.mod_small _ _ V).
    destruct (pick st w t =? v);reflexivity.
Qed.
Lemma bg k x : B k x -> E (node k) = value 1 (Z.b2z x).
Proof. exact (fun A => A). Qed.
Lemma g k p n w a z (x:bool) y :
  row_at cells p n = Some (assignment k w (VExprCond (node 2) a (RV.lit w z))) ->
  0 < w -> B 2 x -> 0<=z<2^w -> 0<=y<2^w -> E a = value w y ->
  rd d st k = value w (if x then y else z).
Proof.
  intros T W X Z Y A.
  apply (compute _ _ H _ _ _ _ _ _ T). apply resize_same; [exact W|destruct x; assumption|].
  unfold ev; cbn [evalExpr]. unfold ev in A. rewrite A. unfold node;cbn [evalExpr].
  unfold PhysicalGuard.read in X. rewrite X. destruct x;reflexivity.
Qed.
Definition bank_code (v:Z) := (both 4 (both 2 (both 1 (Z.b2z (v =? 7)) (Z.b2z (v =? 6))) (both 1 (Z.b2z (v =? 5)) (Z.b2z (v =? 4)))) (both 2 (both 1 (Z.b2z (v =? 3)) (Z.b2z (v =? 2))) (both 1 (Z.b2z (v =? 1)) (Z.b2z (v =? 0))))).
Lemma bank_code_ok v : 0<=v<2^3 -> 0<=bank_code v<2^8 /\ bank_code v = 2^v.
Proof.
  intro V. assert (v=0 \/ v=1 \/ v=2 \/ v=3 \/ v=4 \/ v=5 \/ v=6 \/ v=7) by lia.
  repeat match goal with P : _ \/ _ |- _ => destruct P end; subst v; vm_compute; repeat constructor; discriminate.
Qed.
Lemma bank (x:bool) : B 2 x ->
  word st 295605 = let v := pick st 3 hbank in if x then 2^v else 1.
Proof.
  intro X. assert (T : proper 3 hbank) by (vm_compute;repeat constructor;discriminate).
  pose proof (test 89989 346 100 3 hbank 7 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89989.
  pose proof (test 89988 346 99 3 hbank 6 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89988.
  pose proof (test 89987 346 98 3 hbank 5 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89987.
  pose proof (test 89986 346 97 3 hbank 4 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89986.
  pose proof (test 89985 346 96 3 hbank 3 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89985.
  pose proof (test 89984 346 95 3 hbank 2 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89984.
  pose proof (test 89983 346 94 3 hbank 1 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89983.
  pose proof (test 89982 346 93 3 hbank 0 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89982.
  destruct (bank_code_ok _ (proj1 (good_tap d st H 3 hbank ltac:(lia) T))) as [L A].
  cbv zeta. rewrite <- A. unfold word.
  rewrite <- (proj1 (typed d st H 348 257 295605 8 ltac:(vm_compute;auto))).
  rewrite (g 295605 348 257 8 (join 8 4 (join 4 2 (join 2 1 (node 89989) (node 89988)) (join 2 1 (node 89987) (node 89986))) (join 4 2 (join 2 1 (node 89985) (node 89984)) (join 2 1 (node 89983) (node 89982)))) 1 x _
    ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) L
    (evaluate_join d st 4 _ _ _ _ ltac:(lia)
    (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89989) (bg _ _ D89988)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89987) (bg _ _ D89986))) (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89985) (bg _ _ D89984)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89983) (bg _ _ D89982))))). reflexivity.
Qed.

Definition line_code (v:Z) := (both 8 (both 4 (both 2 (both 1 (Z.b2z (v =? 15)) (Z.b2z (v =? 14))) (both 1 (Z.b2z (v =? 13)) (Z.b2z (v =? 12)))) (both 2 (both 1 (Z.b2z (v =? 11)) (Z.b2z (v =? 10))) (both 1 (Z.b2z (v =? 9)) (Z.b2z (v =? 8))))) (both 4 (both 2 (both 1 (Z.b2z (v =? 7)) (Z.b2z (v =? 6))) (both 1 (Z.b2z (v =? 5)) (Z.b2z (v =? 4)))) (both 2 (both 1 (Z.b2z (v =? 3)) (Z.b2z (v =? 2))) (both 1 (Z.b2z (v =? 1)) (Z.b2z (v =? 0)))))).
Lemma line_code_ok v : 0<=v<2^4 -> 0<=line_code v<2^16 /\ line_code v = 2^v.
Proof.
  intro V. assert (v=0 \/ v=1 \/ v=2 \/ v=3 \/ v=4 \/ v=5 \/ v=6 \/ v=7 \/ v=8 \/ v=9 \/ v=10 \/ v=11 \/ v=12 \/ v=13 \/ v=14 \/ v=15) by lia.
  repeat match goal with P : _ \/ _ |- _ => destruct P end; subst v; vm_compute; repeat constructor; discriminate.
Qed.
Lemma line (x:bool) : B 2 x ->
  word st 295607 = let v := pick st 4 hline in if x then 2^v else 1.
Proof.
  intro X. assert (T : proper 4 hline) by (vm_compute;repeat constructor;discriminate).
  pose proof (test 89981 346 92 4 hline 15 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89981.
  pose proof (test 89980 346 91 4 hline 14 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89980.
  pose proof (test 89978 346 90 4 hline 13 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89978.
  pose proof (test 89977 346 89 4 hline 12 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89977.
  pose proof (test 89976 346 88 4 hline 11 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89976.
  pose proof (test 89975 346 87 4 hline 10 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89975.
  pose proof (test 89974 346 86 4 hline 9 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89974.
  pose proof (test 89973 346 85 4 hline 8 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89973.
  pose proof (test 89972 346 84 4 hline 7 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89972.
  pose proof (test 89971 346 83 4 hline 6 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89971.
  pose proof (test 89970 346 82 4 hline 5 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89970.
  pose proof (test 89969 346 81 4 hline 4 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89969.
  pose proof (test 89968 346 80 4 hline 3 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89968.
  pose proof (test 89967 346 79 4 hline 2 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89967.
  pose proof (test 89966 346 78 4 hline 1 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89966.
  pose proof (test 89965 346 77 4 hline 0 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89965.
  destruct (line_code_ok _ (proj1 (good_tap d st H 4 hline ltac:(lia) T))) as [L A].
  cbv zeta. rewrite <- A. unfold word.
  rewrite <- (proj1 (typed d st H 348 250 295607 16 ltac:(vm_compute;auto))).
  rewrite (g 295607 348 250 16 (join 16 8 (join 8 4 (join 4 2 (join 2 1 (node 89981) (node 89980)) (join 2 1 (node 89978) (node 89977))) (join 4 2 (join 2 1 (node 89976) (node 89975)) (join 2 1 (node 89974) (node 89973)))) (join 8 4 (join 4 2 (join 2 1 (node 89972) (node 89971)) (join 2 1 (node 89970) (node 89969))) (join 4 2 (join 2 1 (node 89968) (node 89967)) (join 2 1 (node 89966) (node 89965))))) 1 x _
    ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) L
    (evaluate_join d st 8 _ _ _ _ ltac:(lia)
    (evaluate_join d st 4 _ _ _ _ ltac:(lia)
    (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89981) (bg _ _ D89980)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89978) (bg _ _ D89977))) (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89976) (bg _ _ D89975)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89974) (bg _ _ D89973)))) (evaluate_join d st 4 _ _ _ _ ltac:(lia)
    (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89972) (bg _ _ D89971)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89970) (bg _ _ D89969))) (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89968) (bg _ _ D89967)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89966) (bg _ _ D89965)))))). reflexivity.
Qed.

Definition above_code (v:Z) := (both 4 (both 2 (both 1 0 (Z.b2z (v =? 7))) (both 1 (Z.b2z ((v =? 6) || (v =? 7))) (Z.b2z (((v =? 5) || (v =? 6)) || (v =? 7))))) (both 2 (both 1 (Z.b2z ((((v =? 4) || (v =? 5)) || (v =? 6)) || (v =? 7))) (Z.b2z (((((v =? 3) || (v =? 4)) || (v =? 5)) || (v =? 6)) || (v =? 7)))) (both 1 (Z.b2z ((((((v =? 2) || (v =? 3)) || (v =? 4)) || (v =? 5)) || (v =? 6)) || (v =? 7))) (Z.b2z (((((((v =? 1) || (v =? 2)) || (v =? 3)) || (v =? 4)) || (v =? 5)) || (v =? 6)) || (v =? 7)))))).
Lemma above_code_ok v : 0<=v<2^3 -> 0<=above_code v<2^8 /\ above_code v = 2^v-1.
Proof.
  intro V. assert (v=0 \/ v=1 \/ v=2 \/ v=3 \/ v=4 \/ v=5 \/ v=6 \/ v=7) by lia.
  repeat match goal with P : _ \/ _ |- _ => destruct P end; subst v; vm_compute; repeat constructor; discriminate.
Qed.
Lemma above (x:bool) : B 2 x ->
  word st 295606 = let v := pick st 3 hbank in if x then 2^v-1 else 0.
Proof.
  intro X. assert (T : proper 3 hbank) by (vm_compute;repeat constructor;discriminate).
  pose proof (test 89989 346 100 3 hbank 7 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89989.
  pose proof (test 89988 346 99 3 hbank 6 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89988.
  pose proof (gate_or d st H 89964 348 256 89988 89989 _ _ ltac:(vm_compute;reflexivity) D89988 D89989) as D89964.
  pose proof (test 89987 346 98 3 hbank 5 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89987.
  pose proof (gate_or d st H 89961 348 255 89987 89988 _ _ ltac:(vm_compute;reflexivity) D89987 D89988) as D89961.
  pose proof (gate_or d st H 89962 352 211 89961 89989 _ _ ltac:(vm_compute;reflexivity) D89961 D89989) as D89962.
  pose proof (test 89986 346 97 3 hbank 4 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89986.
  pose proof (gate_or d st H 89957 348 254 89986 89987 _ _ ltac:(vm_compute;reflexivity) D89986 D89987) as D89957.
  pose proof (gate_or d st H 89958 352 210 89957 89988 _ _ ltac:(vm_compute;reflexivity) D89957 D89988) as D89958.
  pose proof (gate_or d st H 89960 355 287 89958 89989 _ _ ltac:(vm_compute;reflexivity) D89958 D89989) as D89960.
  pose proof (test 89985 346 96 3 hbank 3 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89985.
  pose proof (gate_or d st H 89952 348 253 89985 89986 _ _ ltac:(vm_compute;reflexivity) D89985 D89986) as D89952.
  pose proof (gate_or d st H 89953 352 209 89952 89987 _ _ ltac:(vm_compute;reflexivity) D89952 D89987) as D89953.
  pose proof (gate_or d st H 89955 355 286 89953 89988 _ _ ltac:(vm_compute;reflexivity) D89953 D89988) as D89955.
  pose proof (gate_or d st H 89956 356 174 89955 89989 _ _ ltac:(vm_compute;reflexivity) D89955 D89989) as D89956.
  pose proof (test 89984 346 95 3 hbank 2 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89984.
  pose proof (gate_or d st H 89947 348 252 89984 89985 _ _ ltac:(vm_compute;reflexivity) D89984 D89985) as D89947.
  pose proof (gate_or d st H 89948 352 208 89947 89986 _ _ ltac:(vm_compute;reflexivity) D89947 D89986) as D89948.
  pose proof (gate_or d st H 89949 355 285 89948 89987 _ _ ltac:(vm_compute;reflexivity) D89948 D89987) as D89949.
  pose proof (gate_or d st H 89950 356 173 89949 89988 _ _ ltac:(vm_compute;reflexivity) D89949 D89988) as D89950.
  pose proof (gate_or d st H 89951 357 315 89950 89989 _ _ ltac:(vm_compute;reflexivity) D89950 D89989) as D89951.
  pose proof (test 89983 346 94 3 hbank 1 T ltac:(lia) ltac:(lia) ltac:(vm_compute;reflexivity)) as D89983.
  pose proof (gate_or d st H 89940 348 251 89983 89984 _ _ ltac:(vm_compute;reflexivity) D89983 D89984) as D89940.
  pose proof (gate_or d st H 89941 352 207 89940 89985 _ _ ltac:(vm_compute;reflexivity) D89940 D89985) as D89941.
  pose proof (gate_or d st H 89942 355 284 89941 89986 _ _ ltac:(vm_compute;reflexivity) D89941 D89986) as D89942.
  pose proof (gate_or d st H 89943 356 172 89942 89987 _ _ ltac:(vm_compute;reflexivity) D89942 D89987) as D89943.
  pose proof (gate_or d st H 89944 357 314 89943 89988 _ _ ltac:(vm_compute;reflexivity) D89943 D89988) as D89944.
  pose proof (gate_or d st H 89946 358 144 89944 89989 _ _ ltac:(vm_compute;reflexivity) D89944 D89989) as D89946.
  destruct (above_code_ok _ (proj1 (good_tap d st H 3 hbank ltac:(lia) T))) as [L A].
  cbv zeta. rewrite <- A. unfold word.
  rewrite <- (proj1 (typed d st H 359 102 295606 8 ltac:(vm_compute;auto))).
  rewrite (g 295606 359 102 8 (join 8 4 (join 4 2 (join 2 1 (RV.lit 1 0) (node 89989)) (join 2 1 (node 89964) (node 89962))) (join 4 2 (join 2 1 (node 89960) (node 89956)) (join 2 1 (node 89951) (node 89946)))) 0 x _
    ltac:(vm_compute;reflexivity) ltac:(lia) X ltac:(lia) L
    (evaluate_join d st 4 _ _ _ _ ltac:(lia)
    (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (eq_refl : E (RV.lit 1 0) = value 1 0) (bg _ _ D89989)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89964) (bg _ _ D89962))) (evaluate_join d st 2 _ _ _ _ ltac:(lia)
    (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89960) (bg _ _ D89956)) (evaluate_join d st 1 _ _ _ _ ltac:(lia)
    (bg _ _ D89951) (bg _ _ D89946))))). reflexivity.
Qed.

End Run.
End RobHead.
