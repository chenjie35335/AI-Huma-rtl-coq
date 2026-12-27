From Coq Require Import List ZArith.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutArbCheck HumaDutReadZero HumaDutPrfUpdate HumaDutArb.
Import ListNotations ReadZero Arb.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs.
Module ArbRows00.
Definition lines0 := [
  Path (L 35067 7 415) (L 35069 25 929) (L 35104 91 68) (L 35105 190 559);
  Path (L 35065 7 287) (L 35066 25 801) (L 35102 90 36) (L 35103 189 11);
  Path (L 35063 7 159) (L 35064 25 673) (L 35100 89 4) (L 35101 163 214);
  Path (L 35061 7 31) (L 35062 25 545) (L 35098 87 68) (L 35099 162 86);
  Path (L 35059 6 1322) (L 35060 25 417) (L 35095 86 36) (L 35097 161 140);
  Path (L 35057 6 1194) (L 35058 25 289) (L 35093 85 4) (L 35094 160 89);
  Path (L 35055 6 1066) (L 35056 25 161) (L 35091 83 68) (L 35092 156 1016);
  Path (L 35053 6 938) (L 35054 25 33) (L 35089 82 36) (L 35090 155 10);
  Path (L 35051 6 810) (L 35052 24 1034) (L 35087 81 4) (L 35088 133 44);
  Path (L 35049 6 682) (L 35050 24 906) (L 35085 79 68) (L 35086 130 775);
  Path (L 35047 6 554) (L 35048 24 778) (L 35083 78 36) (L 35084 129 352);
  Path (L 35045 6 426) (L 35046 24 650) (L 35081 77 4) (L 35082 123 899);
  Path (L 35043 6 298) (L 35044 24 522) (L 35079 75 68) (L 35080 121 203);
  Path (L 35041 6 170) (L 35042 24 394) (L 35077 74 36) (L 35078 118 206);
  Path (L 35039 6 42) (L 35040 24 266) (L 35075 73 4) (L 35076 114 388);
  Path (L 35036 5 1143) (L 35038 24 138) (L 35073 71 68) (L 35074 107 712);
  Path (L 35034 5 1015) (L 35035 24 10) (L 35071 70 36) (L 35072 103 965);
  Path (L 35032 5 887) (L 35033 23 911) (L 35070 69 38) (L 35070 69 38)].
Definition lines1 := [
  Path (L 35142 7 416) (L 35143 25 930) (L 35178 91 70) (L 35179 190 560);
  Path (L 35140 7 288) (L 35141 25 802) (L 35176 90 37) (L 35177 189 12);
  Path (L 35138 7 160) (L 35139 25 674) (L 35174 89 5) (L 35175 163 215);
  Path (L 35136 7 32) (L 35137 25 546) (L 35172 87 69) (L 35173 162 87);
  Path (L 35134 6 1323) (L 35135 25 418) (L 35170 86 37) (L 35171 161 141);
  Path (L 35132 6 1195) (L 35133 25 290) (L 35168 85 5) (L 35169 160 90);
  Path (L 35130 6 1067) (L 35131 25 162) (L 35166 83 69) (L 35167 156 1017);
  Path (L 35128 6 939) (L 35129 25 34) (L 35164 82 37) (L 35165 155 11);
  Path (L 35126 6 811) (L 35127 24 1035) (L 35162 81 5) (L 35163 133 45);
  Path (L 35124 6 683) (L 35125 24 907) (L 35160 79 69) (L 35161 130 776);
  Path (L 35122 6 555) (L 35123 24 779) (L 35158 78 37) (L 35159 129 353);
  Path (L 35119 6 427) (L 35120 24 651) (L 35156 77 5) (L 35157 123 900);
  Path (L 35117 6 299) (L 35118 24 523) (L 35154 75 69) (L 35155 121 204);
  Path (L 35115 6 171) (L 35116 24 395) (L 35152 74 37) (L 35153 118 207);
  Path (L 35113 6 43) (L 35114 24 267) (L 35150 73 5) (L 35151 114 389);
  Path (L 35111 5 1144) (L 35112 24 139) (L 35147 71 69) (L 35148 107 713);
  Path (L 35109 5 1016) (L 35110 24 11) (L 35145 70 37) (L 35146 103 966);
  Path (L 35107 5 888) (L 35108 23 912) (L 35144 69 39) (L 35144 69 39)].
Definition lines2 := [
  Path (L 35217 7 417) (L 35218 25 931) (L 35253 91 72) (L 35254 190 561);
  Path (L 35215 7 289) (L 35216 25 803) (L 35251 90 38) (L 35252 189 13);
  Path (L 35213 7 161) (L 35214 25 675) (L 35249 89 6) (L 35250 163 216);
  Path (L 35211 7 33) (L 35212 25 547) (L 35247 87 70) (L 35248 162 88);
  Path (L 35209 6 1324) (L 35210 25 419) (L 35245 86 38) (L 35246 161 142);
  Path (L 35207 6 1196) (L 35208 25 291) (L 35243 85 6) (L 35244 160 91);
  Path (L 35204 6 1068) (L 35206 25 163) (L 35241 83 70) (L 35242 156 1018);
  Path (L 35202 6 940) (L 35203 25 35) (L 35239 82 38) (L 35240 155 12);
  Path (L 35200 6 812) (L 35201 24 1036) (L 35237 81 6) (L 35238 133 46);
  Path (L 35198 6 684) (L 35199 24 908) (L 35235 79 70) (L 35236 130 777);
  Path (L 35196 6 556) (L 35197 24 780) (L 35232 78 38) (L 35234 129 354);
  Path (L 35194 6 428) (L 35195 24 652) (L 35230 77 6) (L 35231 123 901);
  Path (L 35192 6 300) (L 35193 24 524) (L 35228 75 70) (L 35229 121 205);
  Path (L 35190 6 172) (L 35191 24 396) (L 35226 74 38) (L 35227 118 208);
  Path (L 35188 6 44) (L 35189 24 268) (L 35224 73 6) (L 35225 114 390);
  Path (L 35186 5 1145) (L 35187 24 140) (L 35222 71 70) (L 35223 107 714);
  Path (L 35184 5 1017) (L 35185 24 12) (L 35220 70 38) (L 35221 103 967);
  Path (L 35182 5 889) (L 35183 23 913) (L 35219 69 40) (L 35219 69 40)].
Definition lines3 := [
  Path (L 35292 7 418) (L 35293 25 932) (L 35328 91 74) (L 35329 190 562);
  Path (L 35290 7 290) (L 35291 25 804) (L 35326 90 39) (L 35327 189 14);
  Path (L 35287 7 162) (L 35288 25 676) (L 35324 89 7) (L 35325 163 217);
  Path (L 35285 7 34) (L 35286 25 548) (L 35322 87 71) (L 35323 162 89);
  Path (L 35283 6 1325) (L 35284 25 420) (L 35320 86 39) (L 35321 161 143);
  Path (L 35281 6 1197) (L 35282 25 292) (L 35318 85 7) (L 35319 160 92);
  Path (L 35279 6 1069) (L 35280 25 164) (L 35315 83 71) (L 35316 156 1019);
  Path (L 35277 6 941) (L 35278 25 36) (L 35313 82 39) (L 35314 155 13);
  Path (L 35275 6 813) (L 35276 24 1037) (L 35311 81 7) (L 35312 133 47);
  Path (L 35273 6 685) (L 35274 24 909) (L 35309 79 71) (L 35310 130 778);
  Path (L 35271 6 557) (L 35272 24 781) (L 35307 78 39) (L 35308 129 355);
  Path (L 35269 6 429) (L 35270 24 653) (L 35305 77 7) (L 35306 123 902);
  Path (L 35267 6 301) (L 35268 24 525) (L 35303 75 71) (L 35304 121 206);
  Path (L 35265 6 173) (L 35266 24 397) (L 35301 74 39) (L 35302 118 209);
  Path (L 35263 6 45) (L 35264 24 269) (L 35299 73 7) (L 35300 114 391);
  Path (L 35261 5 1146) (L 35262 24 141) (L 35297 71 71) (L 35298 107 715);
  Path (L 35259 5 1018) (L 35260 24 13) (L 35295 70 39) (L 35296 103 968);
  Path (L 35256 5 890) (L 35257 23 914) (L 35294 69 41) (L 35294 69 41)].
Local Lemma checked :
  ArbCheck.verified 0%nat lines0 /\
  ArbCheck.verified 1%nat lines1 /\
  ArbCheck.verified 2%nat lines2 /\
  ArbCheck.verified 3%nat lines3.
Proof.
  apply (ArbCheck.certify [
    false;false;false;false;false;true;true;true;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;true;true;true;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;true;true;true;false;true;true;true;false;true;true;true;
    false;true;true;true;false;true;true;true;false;true;true;true;false;false;false;false;
    false;false;false;false;false;false;false;true;false;false;false;true;false;false;false;false;
    false;false;true;false;false;false;true;false;false;true;false;true;false;false;false;false;
    false;true;true;false;false;true;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;true;true;false;false;false;
    true;true;true;true;false;false;false;false;false;false;false;false;false;false;false;false;
    false;false;false;false;false;false;false;false;false;false;false;false;false;true;true]).
  vm_compute. reflexivity.
Qed.
Lemma cert0 : exists r, nth_error PrfUpdate.rows 0 = Some r /\ wiring 0 r lines0.
Proof. exact (proj1 checked). Qed.
Lemma cert1 : exists r, nth_error PrfUpdate.rows 1 = Some r /\ wiring 1 r lines1.
Proof. exact (proj1 (proj2 checked)). Qed.
Lemma cert2 : exists r, nth_error PrfUpdate.rows 2 = Some r /\ wiring 2 r lines2.
Proof. exact (proj1 (proj2 (proj2 checked))). Qed.
Lemma cert3 : exists r, nth_error PrfUpdate.rows 3 = Some r /\ wiring 3 r lines3.
Proof. exact (proj2 (proj2 (proj2 checked))). Qed.
End ArbRows00.
