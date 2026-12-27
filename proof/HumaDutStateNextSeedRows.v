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
From Huma Require Import HumaDutStateNextArray.
Module StateNextSeedRows.
Import Frame NativeStore Bus ExDivZero.
Definition locations:list (Z*list Z):=[
 (427,[562;563;564;565;566;567;568;569;570;571;572;573;574;575;576;577;578;579;580;581;582;583;584;585;586;587;588;589;590;591;592;593;594;595;596;597;598;599;600;601;602;603;604;605;606;607;608;609;610;611;612;613;614;615;616;617;618;619;620;621;622;623;624;625;626;627;628;629;630;631;632;633;634;635;636;637;638;639;640;641;642;643;644;645;646;647;648;649;650;651;652;653;654;655;656;657;658;659;660;661;662;663;664;665;666;667;668;669;670;671;672;673;674;675;676;677;678;679;680;681;682;683;684;685;686;687;688;689]);
 (863,[90;91;92;93;94;95;96;97;98;99;100;101;102;103;104;105;106;107;108;109;110;111;112;113;114;115;116;117;118;119;120;121;122;123;124;125;126;127;128;129;130;131;132;133;134;135;136;137;138;139;140;141;142;143;144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159;160;161;162;163;164;165;166;167;168;169;170;171;172;173;174;175;176;177;178;179;180;181;182;183;184;185;186;187;188;189;190;191;192;193;194;195;196;197;198;199;200;201;202;203;204;205;206;207;208;209;210;211;212;213;214;215;216;217])].
Definition seed:Z:=153080611852644341758429946202890840143790986325340718238058245242149263105185772446504033209726370740939382802496277280399083858260180146993708945046782802879870889154695391406480758901238705320153377.
Definition raw := Eval vm_compute in
 match row_at cells 431 228 with
 | Some (RV.Eqn _ _ _ _ (VExprBinOp _ (VExprCast _ (VExprCond _ a _)) _))=>a
 |_=>RV.num 0 end.
Definition slice j:=Tap 278783 896 (Some (j*7)) 431 228.
Definition capture j:=RV.resize 7 (tap_expr 7 (slice j)).
Definition slot m i :=
 let j:=Z.of_nat i in
 match get m (StateNextArray.entry j) with
 | Some (_,_,RV.Eqn _ w true None y)=>(w=?7) && ExDivShape.same y (capture j) &&
   (bitSlice seed (j*7) (j*7+7)=?if j<?95 then j+33 else 0)
 |_=>false end.
Lemma checked: forallb (slot (prepare locations)) (seq 0 128)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma source:row_at cells 431 228=Some (assignment 278783 896 (VExprCond (node 2) raw (RV.lit 896 seed))).
Proof. vm_compute;reflexivity. Qed.
Lemma ready:ResetZero.clear (prepare locations) Unique.Leaf false raw=Some false.
Proof. vm_compute;reflexivity. Qed.
Lemma small:0<=seed<2^896.
Proof. vm_compute;split;reflexivity || discriminate. Qed.
End StateNextSeedRows.
