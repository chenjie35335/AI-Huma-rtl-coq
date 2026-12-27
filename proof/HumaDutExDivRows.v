From Stdlib Require Import List ZArith.
From Huma Require Import HumaDutExDivZero HumaDutExDivShape.
Import ListNotations ExDivZero ExDivShape.
Local Open Scope Z_scope.
From Huma Require Import HumaDutExDivRowsData
 HumaDutExDivRowsPart0
 HumaDutExDivRowsPart1
 HumaDutExDivRowsPart2
 HumaDutExDivRowsPart3
 HumaDutExDivRowsPart4
 HumaDutExDivRowsPart5
 HumaDutExDivRowsPart6
 HumaDutExDivRowsPart7
 HumaDutExDivRowsPart8
 HumaDutExDivRowsPart9
 HumaDutExDivRowsPart10
 HumaDutExDivRowsPart11
 HumaDutExDivRowsPart12
 HumaDutExDivRowsPart13.
Module ExDivRows.
Include ExDivRowsData.
Definition locations := [
 (575,[294;295;296;297;298;299;300;301]);
 (577,[495;496;497;498;499;500;501;502]);
 (651,[527;531]);
 (743,[661;665]);
 (744,[741;745]);
 (754,[37]);
 (756,[258]);
 (775,[1143;1144;1145]);
 (776,[0;1;2;3;15;20;25;30;35;40;45;50;55;60;65;70;75;80;85;90;95;100;105;110;115;120;125;130;135;140;145;150;155;160;165;170;175;180;185;190;195;200;205;210;215;220;225;230;235;240;245;250;255;260;265;270;275;280;285;290;295;300;305;310;315]);
 (777,[0;5;10;352;353;354;355;356;357;358;368;373;378;383;388;393;398;403;408;413;418;423;428;433;438;443;448;453;458;463;468;473;478;483;488;493;498;503;508;513;518;523;528;533;538;543;548;553;558;563;568;573;578;583;588;593;598;603;608;613;618;623;628;633;638;643;648;653;658;663;668;673;678;683]);
 (778,[614;627;629;631;633;635;637;639;641;643;645;647;649;651;653;655;657;659;661;663;665;667;669;671;673;675;677;679;681;683;685;687;689;691;693;695;697;699;701;703;705;707;709;711;713;715;717;719;721;723;725;727;729;731;733;735;737;739;741;743;745;747;749;751;753]);
 (848,[876;911;946;981;1016;1051;1086;1121]);
 (849,[746;862;1039;1072;1105;1138;1171;1204;1237;1270;1303;1336;1369;1402;1435]);
 (850,[14;47;80;113;146;179;212;245;278;311;344;377;410;443;476;509;542;575;608;641;674;707;740;773;806;839;872;905;938;971;1004;1037;1070;1103;1136;1169;1202;1235;1268;1301;1334;1367;1400;1433;1466]);
 (851,[14;47;80;113;146;179]);
 (863,[236;265;294;323;352;381;410;439])].
Definition outputs_ok m f := forallb (fun a=>certified m f false true (fst a) (snd a)) ff.
Definition test :=
  let m := prepare locations in
  batch m ff blank true rst=true /\
  path state0 comb state14 /\
  outputs_ok m state14=true /\
  has state0 236718 0=true /\ has state0 236834 0=true.
Lemma tested : test.
Proof.
  unfold test. split;[vm_compute;reflexivity|]. split.
  - change (path state0 (comb0 ++ comb100 ++ comb200 ++ comb300 ++ comb400 ++ comb500 ++ comb600 ++ comb700 ++ comb800 ++ comb900 ++ comb1000 ++ comb1100 ++ comb1200 ++ comb1300) state14).
    refine (append _ _ _ _ _ ExDivRowsPart0.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart1.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart2.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart3.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart4.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart5.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart6.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart7.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart8.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart9.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart10.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart11.checked _).
    refine (append _ _ _ _ _ ExDivRowsPart12.checked _).
    exact ExDivRowsPart13.checked.
  - split;[vm_compute; reflexivity|]. split;vm_compute;reflexivity.
Qed.
End ExDivRows.
