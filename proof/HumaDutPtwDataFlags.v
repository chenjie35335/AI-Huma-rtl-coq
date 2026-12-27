From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutReadRoute.
From Huma Require Import HumaDutReadZero HumaDutPc.

Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess.

From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutLoadDecode.
Module PtwDataFlags.
Import PtwRefFault PtwAccess.
Definition leaf z (top:bool) p sr (wr:bool) :=
 let formed:=encoded z && (Z.testbit z 1 || Z.testbit z 3) in
 let base:=if top then formed && (bitSlice z 10 20=?0) else formed in
 let valid:=base && (Z.testbit z 6 && (negb wr || Z.testbit z 7)) in
 let user:=Z.testbit z 0 && negb ((p=?0) && negb (Z.testbit z 4)) &&
    negb (((p=?1) && Z.testbit z 4) && negb (Z.testbit sr 18)) in
 valid && ((user && (Z.testbit z 1 || (Z.testbit sr 19 && Z.testbit z 3)) && negb wr)
        || (user && Z.testbit z 2 && wr)).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis Active:PhysicalGuard.active st.
Let wr:=LoadDecode.writing st.
Lemma modes :
 PhysicalGuard.read d st 213353 (word st 212758=?0) /\
 PhysicalGuard.read d st 213383 (word st 212758=?1) /\
 PhysicalGuard.read d st 213324 (negb wr) /\
 PhysicalGuard.read d st 213471 (negb wr) /\
 PhysicalGuard.read d st 213479 wr.
Proof.
 pose proof (proj1 (proj2 (LoadDecode.decode_logic d st H Active))) as W.
 pose proof (mux _ _ H 213097 251 338 2 213086 (RV.lit 2 2) (RV.lit 2 1) _ 2 1
   ltac:(vm_compute;reflexivity) ltac:(lia) W ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as M.
 split;[exact (PtwAccess.zero _ _ H 213353 42 283 212758 11 68 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto))|].
 split;[exact (PtwHit.equal _ _ H 213383 42 284 2 (node 212758) (RV.lit 2 1) _ 1 ltac:(vm_compute;reflexivity)
    (PhysicalPc.get _ _ H 212758 2 11 68 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]))|].
 unfold wr. destruct M as [_ Y]. unfold ev,node in Y. cbn [evalExpr] in Y.
 split;[|split].
 - apply (compute _ _ H 213324 1 266 172 (VExprBinOp VBinNEq (node 213097) (RV.lit 2 2)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y. destruct (LoadDecode.writing st);reflexivity.
 - apply (compute _ _ H 213471 1 266 173 (VExprBinOp VBinEq (node 213097) (RV.lit 2 1)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y. destruct (LoadDecode.writing st);reflexivity.
 - apply (compute _ _ H 213479 1 266 174 (VExprBinOp VBinEq (node 213097) (RV.lit 2 2)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. rewrite Y. destruct (LoadDecode.writing st);reflexivity.
Qed.
Lemma level_true : flag st 83546=leaf (word st 104268) true (word st 212758) (word st 232778) wr /\
 flag st 212934=table (word st 104268).
Proof.
 destruct modes as (G213353&G213383&G213324&G213471&G213479).
 pose proof (one _ _ H 104268 32 105 101 0 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_0.
 pose proof (one _ _ H 104268 32 105 101 2 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_2.
 pose proof (one _ _ H 104268 32 105 101 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_1.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212809 109 816) (tap_expr 1 (Tap 104268 32 (Some 1) 105 101)) _ ltac:(vm_compute;reflexivity) F104268_1) as G212809.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212815 115 4) (tap_expr 1 (Tap 104268 32 (Some 2) 105 101)) (node 212809) _ _ ltac:(vm_compute;reflexivity) F104268_2 G212809) as G212815.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212820 119 174) (node 212815) _ ltac:(vm_compute;reflexivity) G212815) as G212820.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212831 122 150) (tap_expr 1 (Tap 104268 32 (Some 0) 105 101)) (node 212820) _ _ ltac:(vm_compute;reflexivity) F104268_0 G212820) as G212831.
 pose proof (good_tap _ _ H 2 (Tap 104268 32 (Some 30) 105 101) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as F104268_30.
 pose proof (PtwRefFault.reduce _ _ H 212835 109 817 _ (tap_expr 2 (Tap 104268 32 (Some 30) 105 101)) _ ltac:(vm_compute;reflexivity) F104268_30) as G212835.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212842 115 5) (node 212835) _ ltac:(vm_compute;reflexivity) G212835) as G212842.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212850 124 264) (node 212831) (node 212842) _ _ ltac:(vm_compute;reflexivity) G212831 G212842) as G212850.
 pose proof (one _ _ H 104268 32 105 101 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_3.
 pose proof (PtwGate.either _ _ H (ReadZero.L 212869 109 818) (tap_expr 1 (Tap 104268 32 (Some 1) 105 101)) (tap_expr 1 (Tap 104268 32 (Some 3) 105 101)) _ _ ltac:(vm_compute;reflexivity) F104268_1 F104268_3) as G212869.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83523 129 790) (node 212850) (node 212869) _ _ ltac:(vm_compute;reflexivity) G212850 G212869) as G83523.
 pose proof (good_tap _ _ H 10 (Tap 104268 32 (Some 10) 105 101) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as F104268_10.
 pose proof (PtwRefFault.reduce _ _ H 213305 109 820 _ (tap_expr 10 (Tap 104268 32 (Some 10) 105 101)) _ ltac:(vm_compute;reflexivity) F104268_10) as G213305.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213313 115 8) (node 213305) _ ltac:(vm_compute;reflexivity) G213305) as G213313.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83532 131 53) (node 83523) (node 213313) _ _ ltac:(vm_compute;reflexivity) G83523 G213313) as G83532.
 pose proof (one _ _ H 104268 32 105 101 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_6.
 pose proof (one _ _ H 104268 32 105 101 7 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_7.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213332 267 714) (node 213324) (tap_expr 1 (Tap 104268 32 (Some 7) 105 101)) _ _ ltac:(vm_compute;reflexivity) G213324 F104268_7) as G213332.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213337 268 140) (tap_expr 1 (Tap 104268 32 (Some 6) 105 101)) (node 213332) _ _ ltac:(vm_compute;reflexivity) F104268_6 G213332) as G213337.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83537 268 518) (node 83532) (node 213337) _ _ ltac:(vm_compute;reflexivity) G83532 G213337) as G83537.
 pose proof (one _ _ H 104268 32 105 101 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104268_4.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213356 109 821) (tap_expr 1 (Tap 104268 32 (Some 4) 105 101)) _ ltac:(vm_compute;reflexivity) F104268_4) as G213356.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213364 115 9) (node 213353) (node 213356) _ _ ltac:(vm_compute;reflexivity) G213353 G213356) as G213364.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213371 119 176) (node 213364) _ ltac:(vm_compute;reflexivity) G213364) as G213371.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213378 122 151) (tap_expr 1 (Tap 104268 32 (Some 0) 105 101)) (node 213371) _ _ ltac:(vm_compute;reflexivity) F104268_0 G213371) as G213378.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213394 109 822) (node 213383) (tap_expr 1 (Tap 104268 32 (Some 4) 105 101)) _ _ ltac:(vm_compute;reflexivity) G213383 F104268_4) as G213394.
 pose proof (one _ _ H 232778 32 846 812 18 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F232778_18.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213397 11 59) (tap_expr 1 (Tap 232778 32 (Some 18) 846 812)) _ ltac:(vm_compute;reflexivity) F232778_18) as G213397.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213404 115 10) (node 213394) (node 213397) _ _ ltac:(vm_compute;reflexivity) G213394 G213397) as G213404.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213412 119 177) (node 213404) _ ltac:(vm_compute;reflexivity) G213404) as G213412.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213418 124 265) (node 213378) (node 213412) _ _ ltac:(vm_compute;reflexivity) G213378 G213412) as G213418.
 pose proof (one _ _ H 232778 32 846 812 19 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F232778_19.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213433 109 823) (tap_expr 1 (Tap 232778 32 (Some 19) 846 812)) (tap_expr 1 (Tap 104268 32 (Some 3) 105 101)) _ _ ltac:(vm_compute;reflexivity) F232778_19 F104268_3) as G213433.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213437 115 11) (tap_expr 1 (Tap 104268 32 (Some 1) 105 101)) (node 213433) _ _ ltac:(vm_compute;reflexivity) F104268_1 G213433) as G213437.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213444 129 792) (node 213418) (node 213437) _ _ ltac:(vm_compute;reflexivity) G213418 G213437) as G213444.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213477 267 716) (node 213444) (node 213471) _ _ ltac:(vm_compute;reflexivity) G213444 G213471) as G213477.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213456 129 793) (node 213418) (tap_expr 1 (Tap 104268 32 (Some 2) 105 101)) _ _ ltac:(vm_compute;reflexivity) G213418 F104268_2) as G213456.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213480 267 718) (node 213456) (node 213479) _ _ ltac:(vm_compute;reflexivity) G213456 G213479) as G213480.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213482 268 142) (node 213477) (node 213480) _ _ ltac:(vm_compute;reflexivity) G213477 G213480) as G213482.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83546 269 637) (node 83537) (node 213482) _ _ ltac:(vm_compute;reflexivity) G83537 G213482) as G83546.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212897 115 6) (node 212869) _ ltac:(vm_compute;reflexivity) G212869) as G212897.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212906 129 791) (node 212850) (node 212897) _ _ ltac:(vm_compute;reflexivity) G212850 G212897) as G212906.
 pose proof (PtwGate.either _ _ H (ReadZero.L 212914 109 819) (tap_expr 1 (Tap 104268 32 (Some 4) 105 101)) (tap_expr 1 (Tap 104268 32 (Some 6) 105 101)) _ _ ltac:(vm_compute;reflexivity) F104268_4 F104268_6) as G212914.
 pose proof (PtwGate.either _ _ H (ReadZero.L 212918 115 7) (node 212914) (tap_expr 1 (Tap 104268 32 (Some 7) 105 101)) _ _ ltac:(vm_compute;reflexivity) G212914 F104268_7) as G212918.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212926 119 175) (node 212918) _ ltac:(vm_compute;reflexivity) G212918) as G212926.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212934 131 54) (node 212906) (node 212926) _ _ ltac:(vm_compute;reflexivity) G212906 G212926) as G212934.
 pose proof (ReadRoute.bit_value _ _ _ _ G83546) as X.
 rewrite !negb_involutive in X.
 split;[exact X|]. pose proof (ReadRoute.bit_value _ _ _ _ G212934) as Y.
 rewrite !negb_involutive in Y. rewrite <-pointer. exact Y.
Qed.
Lemma level_false : flag st 83578=leaf (word st 104328) false (word st 212758) (word st 232778) wr.
Proof.
 destruct modes as (G213353&G213383&G213324&G213471&G213479).
 pose proof (one _ _ H 104328 32 105 104 0 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_0.
 pose proof (one _ _ H 104328 32 105 104 2 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_2.
 pose proof (one _ _ H 104328 32 105 104 1 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_1.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212964 109 824) (tap_expr 1 (Tap 104328 32 (Some 1) 105 104)) _ ltac:(vm_compute;reflexivity) F104328_1) as G212964.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212971 115 12) (tap_expr 1 (Tap 104328 32 (Some 2) 105 104)) (node 212964) _ _ ltac:(vm_compute;reflexivity) F104328_2 G212964) as G212971.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212978 119 178) (node 212971) _ ltac:(vm_compute;reflexivity) G212971) as G212978.
 pose proof (PtwGate.both _ _ H (ReadZero.L 212983 122 152) (tap_expr 1 (Tap 104328 32 (Some 0) 105 104)) (node 212978) _ _ ltac:(vm_compute;reflexivity) F104328_0 G212978) as G212983.
 pose proof (good_tap _ _ H 2 (Tap 104328 32 (Some 30) 105 104) ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)) as F104328_30.
 pose proof (PtwRefFault.reduce _ _ H 212994 109 825 _ (tap_expr 2 (Tap 104328 32 (Some 30) 105 104)) _ ltac:(vm_compute;reflexivity) F104328_30) as G212994.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 212997 115 13) (node 212994) _ ltac:(vm_compute;reflexivity) G212994) as G212997.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213004 124 266) (node 212983) (node 212997) _ _ ltac:(vm_compute;reflexivity) G212983 G212997) as G213004.
 pose proof (one _ _ H 104328 32 105 104 3 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_3.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213021 109 826) (tap_expr 1 (Tap 104328 32 (Some 1) 105 104)) (tap_expr 1 (Tap 104328 32 (Some 3) 105 104)) _ _ ltac:(vm_compute;reflexivity) F104328_1 F104328_3) as G213021.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83564 129 794) (node 213004) (node 213021) _ _ ltac:(vm_compute;reflexivity) G213004 G213021) as G83564.
 pose proof (one _ _ H 104328 32 105 104 6 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_6.
 pose proof (one _ _ H 104328 32 105 104 7 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_7.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213123 267 713) (node 213324) (tap_expr 1 (Tap 104328 32 (Some 7) 105 104)) _ _ ltac:(vm_compute;reflexivity) G213324 F104328_7) as G213123.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213131 268 139) (tap_expr 1 (Tap 104328 32 (Some 6) 105 104)) (node 213123) _ _ ltac:(vm_compute;reflexivity) F104328_6 G213123) as G213131.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83573 268 517) (node 83564) (node 213131) _ _ ltac:(vm_compute;reflexivity) G83564 G213131) as G83573.
 pose proof (one _ _ H 104328 32 105 104 4 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F104328_4.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213154 109 827) (tap_expr 1 (Tap 104328 32 (Some 4) 105 104)) _ ltac:(vm_compute;reflexivity) F104328_4) as G213154.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213162 115 14) (node 213353) (node 213154) _ _ ltac:(vm_compute;reflexivity) G213353 G213154) as G213162.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213169 119 179) (node 213162) _ ltac:(vm_compute;reflexivity) G213162) as G213169.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213176 122 153) (tap_expr 1 (Tap 104328 32 (Some 0) 105 104)) (node 213169) _ _ ltac:(vm_compute;reflexivity) F104328_0 G213169) as G213176.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213191 109 828) (node 213383) (tap_expr 1 (Tap 104328 32 (Some 4) 105 104)) _ _ ltac:(vm_compute;reflexivity) G213383 F104328_4) as G213191.
 pose proof (one _ _ H 232778 32 846 812 18 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F232778_18.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213397 11 59) (tap_expr 1 (Tap 232778 32 (Some 18) 846 812)) _ ltac:(vm_compute;reflexivity) F232778_18) as G213397.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213200 115 15) (node 213191) (node 213397) _ _ ltac:(vm_compute;reflexivity) G213191 G213397) as G213200.
 pose proof (PtwGate.gate _ _ H (ReadZero.L 213209 119 180) (node 213200) _ ltac:(vm_compute;reflexivity) G213200) as G213209.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213215 124 267) (node 213176) (node 213209) _ _ ltac:(vm_compute;reflexivity) G213176 G213209) as G213215.
 pose proof (one _ _ H 232778 32 846 812 19 ltac:(vm_compute;auto) ltac:(lia) ltac:(lia)) as F232778_19.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213230 109 829) (tap_expr 1 (Tap 232778 32 (Some 19) 846 812)) (tap_expr 1 (Tap 104328 32 (Some 3) 105 104)) _ _ ltac:(vm_compute;reflexivity) F232778_19 F104328_3) as G213230.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213234 115 16) (tap_expr 1 (Tap 104328 32 (Some 1) 105 104)) (node 213230) _ _ ltac:(vm_compute;reflexivity) F104328_1 G213230) as G213234.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213241 129 795) (node 213215) (node 213234) _ _ ltac:(vm_compute;reflexivity) G213215 G213234) as G213241.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213273 267 715) (node 213241) (node 213471) _ _ ltac:(vm_compute;reflexivity) G213241 G213471) as G213273.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213253 129 796) (node 213215) (tap_expr 1 (Tap 104328 32 (Some 2) 105 104)) _ _ ltac:(vm_compute;reflexivity) G213215 F104328_2) as G213253.
 pose proof (PtwGate.both _ _ H (ReadZero.L 213285 267 717) (node 213253) (node 213479) _ _ ltac:(vm_compute;reflexivity) G213253 G213479) as G213285.
 pose proof (PtwGate.either _ _ H (ReadZero.L 213292 268 141) (node 213273) (node 213285) _ _ ltac:(vm_compute;reflexivity) G213273 G213285) as G213292.
 pose proof (PtwGate.both _ _ H (ReadZero.L 83578 269 636) (node 83573) (node 213292) _ _ ltac:(vm_compute;reflexivity) G83573 G213292) as G83578.
 pose proof (ReadRoute.bit_value _ _ _ _ G83578) as X.
 rewrite !negb_involutive in X.
 exact X.
Qed.
End Circuit.
End PtwDataFlags.
