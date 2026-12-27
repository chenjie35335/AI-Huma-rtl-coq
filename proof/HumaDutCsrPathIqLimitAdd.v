From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqHit HumaDutStqFastTypeQBValid HumaDutLoadAddress HumaDutSelect HumaDutPack.
Import Select Pack.
From Huma Require Import HumaDutCsrPathIqLimitProd HumaDutCsrPathSnapPins HumaDutCsrPathLimitPins
 HumaDutCsrPathLimitSum HumaDutRobDoneTally HumaDutStateNextPushRank HumaDutReclaim HumaDutResultCheck.
Module CsrPathIqLimitAdd.
Import CsrPathSnapPins RobTally CsrPathIqLimitProd.
Definition rows:=["17015000004711701610150097170166064004317016810200571701701060160170172110046417017411603601701761200085"%pstring;
 "17061606400201706201020016170624106014217062811004481706321160352170636120007717064012206421706441250190"%pstring;
 "17112906400211711331020017171136106014317114011004491711441160353171148120007817115112206431711551250191"%pstring;
 "17173306400221717361020018171740106014417174411004501717481160354171752120007917175612206441717601250192"%pstring;
 "17227606400231722791020019172283106014517228611004511722911160355172294120008017229712206451723011250193"%pstring;
 "17289006400241728911020020172892106014617289311004521728941160356172901120008117290912206461729121250194"%pstring;
 "17362006400251736211020021173622106014717362311004531736241160357173625120008217362612206471736271250195"%pstring;
 "17454306400331745511020050174558106015517456511004611745701160358174578120008317458612206481745921250196"%pstring].
Definition acc i j:=pin (nth i rows ""%pstring) j.
Definition partial i j:=match j with O=>RV.lit 4 0|S b=>op (acc i b) end.
Definition term j:=join 4 1 (RV.lit 3 0) (tap_expr 1 (Tap 169648 7 (Some (Z.of_nat j)) 15 80)).
Definition increment i j:=if (j<?i)%nat then term j else RV.lit 4 0.
Definition eqn i j:=VExprBinOp VBinAdd (partial i j) (increment i j).
Local Definition marks:=Eval vm_compute in map (fun i=>existsb (Nat.eqb i) [0;15;64;102;106;110;116;120;122;125]%nat) (seq 0 126).
Local Lemma cert:(let f:=ResultCheck.cache marks in forallb
 (fun i=>forallb (fun j=>eq_test f (acc i j) 4 (eqn i j)) (seq 0 8)) (seq 0 8))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma adder i j:(i<8)%nat -> (j<8)%nat -> drives (acc i j) 4 (eqn i j).
Proof.
 intros I J. pose proof cert as C. cbv zeta in C.
 apply forallb_forall with (x:=i) in C;[|apply in_seq;lia].
 apply forallb_forall with (x:=j) in C;[|apply in_seq;lia]. exact (wired _ _ _ _ C).
Qed.
Lemma target i:(i<8)%nat -> id (CsrPathLimitPins.prev i)=id (acc i 7).
Proof. intro I. do 8 (destruct i;[vm_compute;reflexivity|]);lia. Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Variable i:nat.
Hypothesis I:(i<8)%nat.
Lemma index j:(j<i)%nat -> ev d st (term j)=value 4 (Z.b2z (producer st j)).
Proof.
 intro J. assert (P:proper 1 (Tap 169648 7 (Some (Z.of_nat j)) 15 80)).
 { split;[exact (width_of _ _ _ circuit)|cbn [offset size];lia]. }
 pose proof (good_tap d st H 1 _ ltac:(lia) P) as G.
 pose proof (StateNextPushRank.widen d st 3 1 _ _ ltac:(lia) ltac:(lia) G) as W.
 change (ev d st (term j)=value 4 (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1))) in W.
 destruct G as [R _]. change (0<=bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)<2) in R.
 unfold producer. rewrite <- Reclaim.extract by lia. rewrite W.
 destruct (Z.eq_dec (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)) 1) as [->|X];[reflexivity|].
 replace (bitSlice (word st 169648) (Z.of_nat j) (Z.of_nat j+1)) with 0 by lia. reflexivity.
Qed.
Lemma count j:(j<=8)%nat -> good d st 4 (partial i j) (tally (producer st) (Nat.min j i)).
Proof.
 induction j as [|j IH];intro J;[split;[cbn [Nat.min tally];lia|reflexivity]|].
 destruct (IH ltac:(lia)) as [X A].
 assert (K:0<=tally (producer st) (Nat.min (S j) i)<2^4)
 by (pose proof (RobTally.range (producer st) (Nat.min (S j) i));lia).
 split;[exact K|]. apply (compute _ _ H _ _ _ _ _ _ (adder i j I J)).
 apply Pack.resize_same;[lia|exact K|]. unfold eqn,increment.
 destruct (Nat.ltb_spec j i) as [U|U].
 - pose proof (index j U) as V. rewrite Nat.min_l by lia. rewrite Nat.min_l in X,A by lia.
   unfold ev. cbn [evalExpr]. unfold ev in A,V. rewrite A,V.
   set (x:=tally (producer st) j) in *. set (y:=Z.b2z (producer st j)).
   assert (Y:0<=y<2^4) by (unfold y;destruct (producer st j);cbn;lia).
   change (value 4 (x mod 2^4 + y mod 2^4)=value 4 (x+y)).
   now rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y).
 - rewrite Nat.min_r by lia. rewrite Nat.min_r in X,A by lia.
   unfold ev. cbn [evalExpr]. unfold ev in A. rewrite A.
   set (x:=tally (producer st) i) in *.
   change (value 4 (x mod 2^4 + 0)=value 4 x). now rewrite (Z.mod_small _ _ X),Z.add_0_r.
Qed.
Theorem older:CsrPathLimitSum.older st i=tally (producer st) i.
Proof.
 pose proof (proj2 (count 8 ltac:(lia))) as A. rewrite Nat.min_r in A by lia.
 change (rd d st (id (acc i 7))=value 4 (tally (producer st) i)) in A.
 rewrite Frame.read_eq in A by exact (proj1 (Frame.lookup _ _ H _ _ _ (adder i 7 I ltac:(lia)))).
 pose proof (target _ I) as E.
 unfold CsrPathLimitSum.older. rewrite E. unfold word. rewrite A. reflexivity.
Qed.
End Net.
End CsrPathIqLimitAdd.
