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
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
From Huma Require Import HumaDutResetZero.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
From Huma Require Import HumaDutResetEval HumaDutResetRows HumaDutInitialBoot HumaDutEdge HumaDutExDivTrace HumaDutLoadCore.
From Huma Require Import HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutDestTrace HumaDutReclaim HumaDutRobDoneTally HumaDutRobDoneBase
 HumaDutMatchExtract HumaDutExLoadAgCheck HumaDutStq HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStateNextCount HumaDutMatchTree HumaDutStqWrite HumaDutPrfPort HumaDutReadZero.
From Huma Require Import HumaDutStateNextCounter HumaDutStateNextBalance.
Module StateNextCounterPort.
Import Frame NativeStore Select Bus ReadZero PrfPort StateNextCounter.
Record path:=Path {idx8:link; permit:link; raw:link; mid:link; result:link; extra1:link; extra2:link}.
Definition lanes:=[
Path (L 183851 218 392) (L 183856 225 2) (L 183861 225 3) (L 183865 247 177) (L 183869 250 251) (L 364529 0 2143) (L 364530 0 2144) ;
Path (L 184094 218 795) (L 184099 228 2) (L 184103 228 3) (L 184108 247 200) (L 184111 250 268) (L 364531 0 2145) (L 364532 0 2146) ;
Path (L 184437 219 181) (L 184442 231 2) (L 184449 231 3) (L 184454 247 223) (L 184460 250 285) (L 364561 1 25) (L 364562 1 26) ;
Path (L 184751 219 588) (L 184761 234 2) (L 184767 234 3) (L 184768 247 246) (L 184769 250 302) (L 364627 1 91) (L 364628 1 92) ;
Path (L 185032 220 11) (L 185036 237 2) (L 185040 237 3) (L 185047 247 269) (L 185054 250 319) (L 364649 1 113) (L 364650 1 114) ;
Path (L 185375 220 422) (L 185382 240 2) (L 185388 240 3) (L 185398 247 292) (L 185403 250 336) (L 364657 1 121) (L 364658 1 122) ;
Path (L 185723 220 835) (L 185724 243 2) (L 185725 243 3) (L 185726 247 315) (L 185727 250 353) (L 364661 1 125) (L 364662 1 126) ;
Path (L 186008 221 276) (L 186009 246 3) (L 186010 246 4) (L 186011 247 338) (L 186012 250 370) (L 364667 1 131) (L 364668 1 132) ].
Definition lane i:=nth i lanes (let x:=L 0 0 0 in Path x x x x x x x).
Definition decode t:=VExprUniOp VUniNeg (RV.resize 8 (join 8 7 (RV.lit 1 0) t)).
Definition valid i p:=
 drives (idx8 p) 8 (decode (tap_expr 7 (StateNextCount.old i))) /\
 drives (permit p) 1 (legal_index (id (idx8 p))) /\
 drives (raw p) 3 (StateNextCounter.port (id (idx8 p))) /\
 drives (mid p) 3 (VExprCond (op (permit p)) (op (raw p)) (op (extra1 p))) /\
 drives (result p) 3 (VExprCond (high (id (idx8 p))) (op (mid p)) (op (extra2 p))) /\
 filler (extra1 p) /\ filler (extra2 p) /\ StateNextBalance.base i=id (result p).
Lemma wires i:(i<8)%nat -> valid i (lane i).
Proof. do 8 (destruct i;[intro;vm_compute;repeat constructor|]);lia. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma invert t a : 0 <= a < 128 -> ev d st t = value 7 a ->
  ev d st (RV.resize 8 (decode t)) = value 8 (255-a).
Proof.
  intros A R. unfold ev,decode,join,RV.resize,RV.cast.
  cbn [evalExpr sfbits]. unfold ev in R. rewrite R.
  assert (K : a = Z.of_nat (Z.to_nat a)) by lia.
  assert (N : (Z.to_nat a < 128)%nat) by lia.
  rewrite K. remember (Z.to_nat a) as i. do 128 (destruct i; [reflexivity|]). lia.
Qed.
Definition count v:=StateNextCounter.data st (127-v).
Lemma read i:routed d st -> (i<8)%nat ->
 word st (StateNextBalance.base i)=count (pick st 7 (StateNextCount.old i)).
Proof.
 intros U I. destruct (wires _ I) as (A&C&X&M&Y&T&F&Z).
 destruct (good_tap d st H 7 _ ltac:(lia) (StateNextCount.old_ok _ I)) as [B L].
 set (a:=pick st 7 (StateNextCount.old i)) in *.
 pose proof (compute _ _ H _ _ _ _ _ _ A (invert _ _ B L)) as Ind.
 destruct (PrfPort.controls d st _ _ B Ind) as [Q [G W]].
 pose proof (compute _ _ H _ _ _ _ _ _ C W) as K.
 pose proof (StateNextCounter.shift _ _ H _ (127-a) (conj (ltac:(lia):0<=127-a<2^7) Q)) as S.
 pose proof (compute _ _ H _ _ _ _ _ _ X S) as Raw.
 assert (V:0<=count a<2^3) by exact (proj1 (good_tap d st H 3 _ ltac:(lia) (proj2 (StateNextCounter.fields (127-a) ltac:(lia))))).
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ M ltac:(lia) V K Raw (U _ _ _ T)) as Mid.
 pose proof (mux_value _ _ H _ _ _ _ _ _ _ _ Y ltac:(lia) V G Mid (U _ _ _ F)) as Result.
 rewrite Z. rewrite (read_eq d st (id (result (lane i))) (proj1 (lookup _ _ H _ _ _ Y))) in Result.
 unfold word. rewrite Result. reflexivity.
Qed.
End Run.
End StateNextCounterPort.
