From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextHit HumaDutMatchFtqLogic HumaDutCapture HumaDutPrfEdge HumaDutCsrIrq.
Module PipelineLoadHeldMmLlcArbiter.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Ltac enum4 n :=
 assert (K:n=Z.of_nat (Z.to_nat n)) by lia;rewrite K;remember (Z.to_nat n) as i;
 do 4 (destruct i;[reflexivity|]);lia.
Definition r:=(Z.b2z (flag st 198334)*8+Z.b2z (flag st 198305)*4+Z.b2z (flag st 198280)*2+Z.b2z (flag st 198258)).
Lemma p198335:word st 198335=(r*17)/2^(word st 268819).
Proof.
 apply (MatchFtqBus.same d st _ 8). split.
 - pose proof (proj1 (PhysicalPc.get _ _ H 268819 2 872 141 ltac:(vm_compute;auto))) as P.
   assert (B:0<=r<=15) by (unfold r;destruct (flag st 198334),(flag st 198305),(flag st 198280),(flag st 198258);cbn;lia).
   split;[apply Z.div_pos;[lia|apply Z.pow_pos_nonneg;lia]|apply Z.div_lt_upper_bound;pose proof (Z.pow_pos_nonneg 2 (word st 268819) ltac:(lia) ltac:(lia));nia].

 - apply (compute d st H 198335 8 416 409 (VExprBinOp VBinShr (join 8 4 (join 4 2 (join 2 1 (node 198334) (node 198305)) (join 2 1 (node 198280) (node 198258))) (join 4 2 (join 2 1 (node 198334) (node 198305)) (join 2 1 (node 198280) (node 198258)))) (node 268819)) _ ltac:(vm_compute;reflexivity)).
 pose proof (tap_bit _ _ H 198334 415 8 ltac:(vm_compute;auto)) as X198334. unfold PhysicalGuard.read,rd in X198334.
 pose proof (tap_bit _ _ H 198305 415 7 ltac:(vm_compute;auto)) as X198305. unfold PhysicalGuard.read,rd in X198305.
 pose proof (tap_bit _ _ H 198280 405 7 ltac:(vm_compute;auto)) as X198280. unfold PhysicalGuard.read,rd in X198280.
 pose proof (tap_bit _ _ H 198258 415 6 ltac:(vm_compute;auto)) as X198258. unfold PhysicalGuard.read,rd in X198258.
 destruct (PhysicalPc.get _ _ H 268819 2 872 141 ltac:(vm_compute;auto)) as [W268819 X268819]. unfold rd in X268819.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198334,X198305,X198280,X198258,X268819.
 unfold r. destruct (flag st 198334),(flag st 198305),(flag st 198280),(flag st 198258);enum4 (word st 268819).
Qed.
Definition q:=(r*17)/2^(word st 268819).
Definition inv:=(15-q mod 16).
Definition low:=(inv+1) mod 16.
Definition choice:=Z.land (q mod 16) low.
Definition amount:=4-word st 268819.
Definition arb:=(choice*17)/2^amount.
Definition index1:=bitSlice arb 1 2+2*bitSlice arb 2 3.
Definition index2:=Z.lor index1 (3*bitSlice arb 3 4).
Lemma r_bounds:0<=r<16.
Proof. unfold r. destruct (flag st 198334),(flag st 198305),(flag st 198280),(flag st 198258);cbn;lia. Qed.
Lemma p_bounds:0<=word st 268819<4.
Proof. exact (proj1 (PhysicalPc.get _ _ H 268819 2 872 141 ltac:(vm_compute;auto))). Qed.
Ltac finite :=
 intros;pose proof r_bounds as RR;pose proof p_bounds as PP;
 unfold index2,index1,arb,amount,choice,low,inv,q in *;
 generalize RR PP;generalize r,(word st 268819);clear;
 intros rr pp R P;
 assert (L:rr=Z.of_nat (Z.to_nat rr)) by lia;
 assert (K:pp=Z.of_nat (Z.to_nat pp)) by lia;
 revert L K;generalize (Z.to_nat rr),(Z.to_nat pp);intros i j L K;subst rr pp;
 do 16 (destruct i as [|i];[do 4 (destruct j as [|j];[vm_compute;try reflexivity;try (split;[intro;discriminate|reflexivity])|]);lia|]);lia.
Lemma p198336:word st 198336=inv.
Proof.
 apply (MatchFtqBus.same d st _ 4). split.
 - finite.
 - apply (compute d st H 198336 4 418 6 (VExprUniOp VUniNeg (RV.resize 4 (VExprPriSelectConstRange (node 198335) (RV.num 3) (RV.num 0)))) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198335 8 416 409 ltac:(vm_compute;auto)) as [W198335 X198335]. unfold rd in X198335.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198335.
 rewrite p198335. finite.
Qed.
Lemma p198338:word st 198338=low.
Proof.
 apply (MatchFtqBus.same d st _ 4). split.
 - finite.
 - apply (compute d st H 198338 4 419 396 (VExprBinOp VBinAdd (node 198336) (RV.lit 4 1)) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198336 4 418 6 ltac:(vm_compute;auto)) as [W198336 X198336]. unfold rd in X198336.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198336.
 rewrite p198336. finite.
Qed.
Lemma p198339:word st 198339=choice.
Proof.
 apply (MatchFtqBus.same d st _ 4). split.
 - finite.
 - apply (compute d st H 198339 4 425 108 (VExprBinOp VBinBAnd (VExprPriSelectConstRange (node 198335) (RV.num 3) (RV.num 0)) (node 198338)) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198335 8 416 409 ltac:(vm_compute;auto)) as [W198335 X198335]. unfold rd in X198335.
 destruct (PhysicalPc.get _ _ H 198338 4 419 396 ltac:(vm_compute;auto)) as [W198338 X198338]. unfold rd in X198338.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198335,X198338.
 rewrite p198335. rewrite p198338. finite.
Qed.
Lemma p198341:word st 198341=amount.
Proof.
 apply (MatchFtqBus.same d st _ 32). split.
 - finite.
 - apply (compute d st H 198341 32 16 620 (VExprBinOp VBinSub (RV.lit 32 4) (join 32 2 (RV.lit 30 0) (node 268819))) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 268819 2 872 141 ltac:(vm_compute;auto)) as [W268819 X268819]. unfold rd in X268819.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X268819.
 finite.
Qed.
Lemma p198342:word st 198342=arb.
Proof.
 apply (MatchFtqBus.same d st _ 8). split.
 - finite.
 - apply (compute d st H 198342 8 428 90 (VExprBinOp VBinShr (join 8 4 (node 198339) (node 198339)) (node 198341)) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198339 4 425 108 ltac:(vm_compute;auto)) as [W198339 X198339]. unfold rd in X198339.
 destruct (PhysicalPc.get _ _ H 198341 32 16 620 ltac:(vm_compute;auto)) as [W198341 X198341]. unfold rd in X198341.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198339,X198341.
 rewrite p198339. rewrite p198341. finite.
Qed.
Lemma p198344:word st 198344=index1.
Proof.
 apply (MatchFtqBus.same d st _ 2). split.
 - finite.
 - apply (compute d st H 198344 2 432 351 (VExprBinOp VBinBOr (join 2 1 (RV.lit 1 0) (VExprPriSelectConstRange (node 198342) (RV.num 1) (RV.num 1))) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 2) (RV.num 2)) (RV.lit 1 0))) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto)) as [W198342 X198342]. unfold rd in X198342.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198342.
 rewrite p198342. finite.
Qed.
Lemma p198345:word st 198345=index2.
Proof.
 apply (MatchFtqBus.same d st _ 2). split.
 - finite.
 - apply (compute d st H 198345 2 436 321 (VExprBinOp VBinBOr (node 198344) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3)) (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3)))) _ ltac:(vm_compute;reflexivity)).
 destruct (PhysicalPc.get _ _ H 198344 2 432 351 ltac:(vm_compute;auto)) as [W198344 X198344]. unfold rd in X198344.
 destruct (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto)) as [W198342 X198342]. unfold rd in X198342.
 unfold ev,RV.resize,RV.cast,node,join,sign. unfold RV.cast. cbn [evalExpr sfbits]. rewrite X198344,X198342.
 rewrite p198344. rewrite p198342. finite.
Qed.
Lemma master:word st 198345=3 -> flag st 198334=true /\ word st 198342=8.
Proof.
 rewrite p198345,p198342.
 unfold index2,index1,arb,amount,choice,low,inv,q,r. pose proof p_bounds as R.
 assert (K:word st 268819=Z.of_nat (Z.to_nat (word st 268819))) by lia.
 rewrite K. remember (Z.to_nat (word st 268819)) as n.
 do 4 (destruct n;[destruct (flag st 198334),(flag st 198305),(flag st 198280),(flag st 198258);vm_compute;intros;try discriminate;auto|]);lia.
Qed.
Lemma result:word st 268505=0 -> word st 198342=8 -> word st 198376=0.
Proof.
 intros A B.
 assert (X198351:rd d st 198351=value 4 0).
 { apply (compute d st H 198351 4 432 354 (VExprBinOp VBinBAnd (node 268505) (join 4 2 (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 0) (RV.num 0)) (VExprPriSelectConstRange (node 198342) (RV.num 0) (RV.num 0))) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 0) (RV.num 0)) (VExprPriSelectConstRange (node 198342) (RV.num 0) (RV.num 0))))) _ ltac:(vm_compute;reflexivity)).
   pose proof (proj2 (PhysicalPc.get _ _ H 268505 4 871 1242 ltac:(vm_compute;auto))) as X268505.
   pose proof (proj2 (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto))) as X198342. rewrite A in X268505. rewrite B in X198342.
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X268505,X198342. reflexivity. }
 assert (X198358:rd d st 198358=value 4 0).
 { apply (compute d st H 198358 4 432 358 (VExprBinOp VBinBAnd (node 268505) (join 4 2 (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 1) (RV.num 1)) (VExprPriSelectConstRange (node 198342) (RV.num 1) (RV.num 1))) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 1) (RV.num 1)) (VExprPriSelectConstRange (node 198342) (RV.num 1) (RV.num 1))))) _ ltac:(vm_compute;reflexivity)).
   pose proof (proj2 (PhysicalPc.get _ _ H 268505 4 871 1242 ltac:(vm_compute;auto))) as X268505.
   pose proof (proj2 (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto))) as X198342. rewrite A in X268505. rewrite B in X198342.
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X268505,X198342. reflexivity. }
 assert (X198359:rd d st 198359=value 4 0).
 { apply (compute d st H 198359 4 436 324 (VExprBinOp VBinBOr (node 198351) (node 198358)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X198351,X198358. reflexivity. }
 assert (X198366:rd d st 198366=value 4 0).
 { apply (compute d st H 198366 4 432 362 (VExprBinOp VBinBAnd (node 268505) (join 4 2 (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 2) (RV.num 2)) (VExprPriSelectConstRange (node 198342) (RV.num 2) (RV.num 2))) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 2) (RV.num 2)) (VExprPriSelectConstRange (node 198342) (RV.num 2) (RV.num 2))))) _ ltac:(vm_compute;reflexivity)).
   pose proof (proj2 (PhysicalPc.get _ _ H 268505 4 871 1242 ltac:(vm_compute;auto))) as X268505.
   pose proof (proj2 (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto))) as X198342. rewrite A in X268505. rewrite B in X198342.
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X268505,X198342. reflexivity. }
 assert (X198367:rd d st 198367=value 4 0).
 { apply (compute d st H 198367 4 439 459 (VExprBinOp VBinBOr (node 198359) (node 198366)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X198359,X198366. reflexivity. }
 assert (X198374:rd d st 198374=value 4 0).
 { apply (compute d st H 198374 4 433 2 (VExprBinOp VBinBAnd (node 268505) (join 4 2 (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3)) (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3))) (join 2 1 (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3)) (VExprPriSelectConstRange (node 198342) (RV.num 3) (RV.num 3))))) _ ltac:(vm_compute;reflexivity)).
   pose proof (proj2 (PhysicalPc.get _ _ H 268505 4 871 1242 ltac:(vm_compute;auto))) as X268505.
   pose proof (proj2 (PhysicalPc.get _ _ H 198342 8 428 90 ltac:(vm_compute;auto))) as X198342. rewrite A in X268505. rewrite B in X198342.
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X268505,X198342. reflexivity. }
 assert (X198376:rd d st 198376=value 4 0).
 { apply (compute d st H 198376 4 441 1060 (VExprBinOp VBinBOr (node 198367) (node 198374)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,RV.resize,RV.cast,node,join. unfold RV.cast. cbn [evalExpr sfbits]. fold (rd d st). rewrite X198367,X198374. reflexivity. }
 apply (MatchFtqBus.same d st 198376 4). split;[lia|exact X198376].
Qed.
End Run.
End PipelineLoadHeldMmLlcArbiter.

