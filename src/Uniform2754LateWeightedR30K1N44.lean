import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,44,30⟩
def factors := Factors.ofNum 5022 8796 5623

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨337,65538,0xd5c7ea727c79ca8000000000000000000000000000000000000d728858be1c014d000000000000000000000000000000000000d75762486cb619100d9093a939edbab400d501c9a0a0be4af00d962029be80a0d200d55836a1b30740800d9d7de142f6bf8f00d5c86c2859afedb00db3961edeb5e53900d72a2863775de8f00db97591e9bd91f400d763824998cfa9300dba9abfca6bcc4100d1461be71bc9406000000000000000000000000000000000000d7e4440c21a9f14000000000000000000000000000000000000d93ac9efceaf874000000000000000000000000000000000000d96bcb28a1b6f6d00d736b36027f304c00d711fa35266943b00d79eaadd25a410900d76dbd74e93eb5500d9143cfb96d1e7e00d7e4cf52478f72500d96e6a04fe4d60600d93c8ba909755e600d9d90a08cfd299700d978d005e3f0e9800d9ccefb18f67a6000d32894e6ae03f23⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨539,65538,0xd953691d2cbe85c00d918730fe2b3abb00d970562d137c98700d92dcaff72ec2f400d97f60551018a6500d930bedd9f143b800d9704317603a1a700d90f62e095531e300d91711c7892094b00d714f95a2e5b9fb00d388d2fc6d3113900cf5eee9c7a9aebd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨448,69465,0xd77bea14632fe1100d7814e661f5a14e00d784d8f400c749400d5b86fef53960bc00d5ded01d407f7fd00d5f4adcc3334e1600cf8b65831591b7900d300d21c994ba2c00d3568f5d97f051100dd35d025726279a00d90e9cfc17b0c9600dd1bf14fcaef1c600d7e7ebea29be7ab00dbe177b8443777100d78742951bd690700db66707511aa0c300d70146f18310cc400d988c137278cdca00d38b087ddcef91e00d3618a292db92ab00c98a34b2954b56200d77c4f8209081e300d781b3d3c53252000d7853e61a69f86600d5b9065ce1cbcde00d5df668aceb541f00d5f54439c16aa3800cf8df7f0bab1c1500d30176b80293a5300d35733f9013853700db730e689a0de7f00d90edd66d062cd300db55290153fac3b00d7e862d3adcd98c00db2224498565e4400d787a802c1aecda00d9b1f55a05988a400d70192284a2bad300d7dcee08859b57f00d38bad19463794600d18f00ff0d265cc00c98ecd7f7a5dd72⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,77028,0xd5628d0d6e9a56b00d567f8e23318a130000000000000000000d363c74fddd42bb00d3823bbbb9797140000000000000000000cd1fe400831ce5300cf42d961fc22c4700db82aae67fe5b3900d745863d95984af00db3db550be8cb7d00d7059d6fa14898500d9db006fd00a91400d56bb5f6456acd600d9335905254a93000d396431574cb90600d71b494b6c4b2f700cfd3fff1f70c8a900cf0d4b1cde147e000c5cca0adab7e84d0000000000000000000d5633ed7f6bddc400d568abd8f54e8cc0000000000000000000d3647441ff064b500d382eeb584d987f0000000000000000000cd1fe2f3fffacf600cf430b8f623794700d9d262225ddada000d7462679070afda00d980c784e6b4f8a00d7061efd27398a600d9208fc1a0a1fa800d56c69b9928476900d7773f5873209b800d396f9e2ce12a3600d55b43b545d395600cfd451270545e6c00cd3f2744c51535a00c59b183aebda056⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨547,82348,0xd3178aff253bdba000000000000000000000000000000000000d100a454c14c42d000000000000000000000000000000000000c9da56db9e755a000d96fb735ff48b0a00d52de43045cf47400d91985d5bef874e00d3c235b15c2470600d7828eeb7320a3300d31b69a53b91ce700d5c2c65b972796800d1149fcc6c9359200d364724af67cfca00cbd2285bae9cad500cb3c71ffae5549500c1b4c3e6d8b5eb2000000000000000000000000000000000000d3181fa0d5c01ec000000000000000000000000000000000000d100cdad4cadd3a000000000000000000000000000000000000c9d1864c7298ea800d7bd95c8407627600d52eb25a9b61a4400d756c1c3a88424d00d3c3554978cecaa00d5d8529de097cd600d31bffe9175eeaa00d51504c40ba31ad00d114cfb54a4daea00d1b8e5c1e1d199a00cbcdf92f6dfbeb900c982a02f7d0d55500c189ec1ea5de24c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨574,86521,0xd564be1cdb74e6300d1d9d2b9ca5feb900d50439e0d0a7d3800d14cf9c56080af200d34e8c25d5fdae400cf805ba4041902700d16534068573d9c00cd462be5e1b9dd500cde52c7dcf5573f00c76ecc21141964a00c58e77fc14deaf200bd46fdc743a2bcd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨457,90324,0xcbb04219ef08c7e00cbbddbef6574fe400cbc6cab43a8733200c90ba023c6d965b00c939bf8b52e6b4800c954073e023463a56c10c568a54c377500c34c80b65c3311300c3be0c2989fca0300d39a5fdcd61ab4500cf44d5ccb5f717500d31b758f74e8caf00cdb07888c404b2400d1530fb7789125600cbcce0aa120c36b00cf465ea70291d8800c964b465eb2912100cb728a68cdee59500c501c4d77dd832100c3199f8b1cac9fb00b9af970887e89c900cbb40563bc8462f00cbc19f3932f099400cbca8dfe0802ce200c90f0d54d7cc53500c93d2cbc63d9a2200c957746f132751456c11f22107f4503d00c352d051c443ebf00c3c45bc4f20d7b000d36ecbf50c89ae000cf472d037f3fccd00d1fdeb794f1a0f400cdb3a84904d529400d1329f3fefd9ebe00cbd0a3f3df87d1b00cf2a5e24c26531b00c9682196fc1bffc00cb5bc9ed0a3b55800c504eca531e09f800c305186c4d71f2500b9c0289372eeb5d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨521,93228,0xc7f6b633b55d9f900c902f2b8b49955b0000000000000000000c5406ef9d80ae8400c574a80d9d761f80000000000000000000bda47a19e16e82300bfb5c7b0325a2b200cffee58084cafae00cb8f338ec9af36300cf55dc89e7713da00cb0110e9d7f8acf00cd8be0db5980bf900c9083c0d8bcbb4800cb782bd6e159c6f00c5977c50973ed6300c7d053033f0166200c13a48ea60a832d00bf65ef0e457db0c00b707d9e539367650000000000000000000c7ffb4a0fae868c00c9077d12aa5f5300000000000000000000c54824e5b50a70e00c57ca44ca58df210000000000000000000bdc46af0af87ae500bfc5eab519b216900cfc9ab202525b2600cb953b9f3e5fc9500cf343937373d95200cb0519f3e436b4000cd669dea4c52a9700c90ccdfe181f67400cb57ab4d35e63d500c59fa52fc99842200c7ae84f1f1d401800c142f2b40ce9f1200bf4c872d870440f00b7102d5575da856⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨599,94549,0xc528992fe099ce1000000000000000000000000000000000000c19acb99d66c8c5000000000000000000000000000000000000bb59fe90f63e85200cd2ce71b74aff4c00c7d37db4f6e965000cb8dbb8d2f1670e00c7298ed809e7b4e00c9c883be0faba6300c52f930ead5e3de00c7b25d40f652aea00c1d09718c63fdaf00c5114a5ef2034be00bd412d9373e226c00bb9f18e5e542c8900b313ba93a41f7dc000000000000000000000000000000000000c537c04184498cf000000000000000000000000000000000000c1b6003e14b197c000000000000000000000000000000000000bb93a4eca7da64000cfd98a33554268300c7e7ea94d9a353f00cf38f643e7bd38500c73705a96b3449400cd673729dd74a0b00c53ed0b01c6ff2f00cb55c940cdd2af500c1ec62a5dcecc2900c7ae15ea2b1ceff00bd5f9a2396cf17000bf46a0276595bca00b3412e50af981bb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1354,95089,0xcd1150a629221b200c521c667f46464500cb671c5bef9cf5500c37022465cbc3d800c998a13a25eddb700c177100be474fb100c77d9358e9d18d400bf1875972d22b0100c3c671361c0637c00b95a48291989b8600bb519fa62facb4200af5e3ae143230d8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨760,110793,0xbf4bbda5004d21700bf57f8bd6719f9e00bf60012759132c000bb5a29c791e2b1600bb95c7cb81b728100bbb7bfe2127957856b372730ae5e400000b58a9af0e7a9b6200b707043ae21512b00c933a2999a137b100c3832be68600ba300c75ac50e9d4beed00c1a2d0addd8cac300c54f6cb69fdf4ba00bf657a2cb82a52e00c308cecddef2f9200bbcd4e1bda995a300bf05be1a5959cf400b72f3be619dd28600b5919053198638b00abdeb0e903550f3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨286,108937,0xbb6f4eee853589c00bb7ba54f0b6abe60000000000000000000b79c4a576b77ea900b7dfcfc857b16cd0000000000000000000b103947eb84a95d00b1fb4ecc458295a00c5425b5db29bde900bf914c35efcf04d00c37194a7827f75800bdba3e424f1a53900c16e371c7278fdf00bb84418709c880600bf2dd0f251b20cd00b9066beadd2fa1400bb4b9bdb9776e6f00b36cfd9d2b1dd3500b1ce951d00202ed00a904cafc9ed591f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,107679,0xb7a9e2b69f2790a000000000000000000000000000000000000b5067490b5aead7000000000000000000000000000000000000ad90b753c918aca00c15dfbe8fba647e00bbb2dad053dfd7700bf96990ea4acc4700b9e69013b60f18200bd9a88b2ffc519a00b7b492cd7222de000bb5a12a6ecff4dd00b5292e56d39559a00b784c0c5511c58800af6c93ce07295e100af02318941998e100a506a81319dbd36⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨393,107151,0xbd8998883c70f8c00b7e65bcf10848b500bbcb159679b782f00b711137b691fddf00b9cfe012df0fe9600b3e88048988f65700b78148aa821100b00b13c3b2e189fb0e00b39768f5c34901a00ab3437efeb615a500a9fe3a78e15f67d009fc857599f32315⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,107980,0xafed88a3f13424000affed1e3a88895800b1051622127e8f300ad002385d2e371900ad2cdb169b07a3d00ad4655c146507c656a3c194bc7cc928100a7136eca776434b00a772d81038fb5d600b9c0a5270ad63f000b511b504ca6873c00b902bd6775ae0d500b32f10be05d929800b7000eb31b6774900b108f42e3f4128200b3991fbd42668d700ad5680ce2c09ac900af8c800590b458900a7ad3c888db384000a70484c4d3b008a009d24e1327eed463⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,108874,0xad13ed01d7ce85000ad1cedf431634000000000000000000000a92e5f7a692764700a960bcc3dea891e0000000000000000000a15b4321d46ff3500a36379d7ae29b5000b5f50e9e2e1bc8a00b12e50bf040b5f000b51f0677a43ae5100af4cd7fb2b6eab000b31bbdbcbe4eb7600ad23355aafa655800afce8856c287cd800a98255eb71a257600abedca9bba7fa7500a501861ca124a7b00a33faa14ff75f1400995cf1c612746ae⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨300,108994,0xa93f8de60072d93000000000000000000000000000000000000a57f0442617e6790000000000000000000000000000000000009f144d830f840fd00b318a8aa7d7b3d800ad503dc4ea3364000b141cc2395643fc00ab7319316bcbab200af4002cdb793f3a00a9477a665d2531200ad083f6c8621dc300a5b28ef31922f1b00a9204cd18806b1b00a1011a4019af3f8009f741a0afb60a800095693a1fffeec6c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨361,109110,0xaf3e9762f83615700a97ac8ddabd427d00ad6cb23bd0dc03000a7a13d1000bd4e700ab6917d6d22a0c800a56d4763386abad00a92509bc1394fd500a1cca62dc342da200a52d8b01ef91ea0009baf7e82b20532d009b77d860fe380f50091411af8d88bd5c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,110180,0xa16fe80d60f273100a17cd50d37fc3fe00a185524ecaa70c0009d747308255c2ff009db59686be86ee9009ddab3fee145c0b56954707c66be21b9009787e10044e5668009906b9ba088931600ab6b130629eaf7500a5aa390afeae5a400a99a4adb7b2de0e00a3ce32e2837d7ac00a78d5e0983445b900a18b1aeec1330f200a5361d0326046a9009df241498dfa48f00a124921721f293b00992f995f1418984009783facece735c8008da69e909f6e5b9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,111118,0x9d9ab0ffe303eed009da82158523b706000000000000000000099b85a471c41043009b00d50d3190906000000000000000000091ffb86a8729dcf0095001b0cb9e701b00a7942f38887496d00a1d588acab537c200a5c5a9a6d499709009ffa52d25d3d76900a3b714832bb23a4009db180a5764442400a15e27ffc56115a009b194950073738d009d6db80457850070095706527b180fe90093e1c9ed72a8a15008b00577effa9060⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,111170,0x99dbcd4b1887a3f000000000000000000000000000000000000971821562a549200000000000000000000000000000000000008f99f106ad21a3f00a3c33218d49cf63009f0471c1649a7ae00a1fb3cd87590a2c009d19cf7bd5573e9009fee87c1e5932ca0099e79c5dfef34e4009d9088a86a3811300973da5fbc7eb8130099adc5fbc7749cb009175b44839c3c5a00911b55519d4effa00870c00f3dd57406⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111161,0x9ffef96a9505592009b250de07a7e4e8009f1f22af850cc0000993cf5b3db63588009d17442eb3bd273009710b7ec2b6a11f0099bdf236fe6bd57009353430218446bc0095c606d1b7685d1008d4151271fac2c7008d1ac1e6bd8c3780081c23dd1ea6d46a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111810,0x931763d8a4ea8dc009320a104324173e009326cb697ab878c008f1f6beea7801f0008f4db163a933d0c008f67d9def763e3d0087041394bf0ac3700893b2b0d28393da008997ebe70779478009d200654d80e4a3009749971bb10ae41009b40e416d9f49d900956071a666c0e4a0099332ee56213e3400932ae0acd070e300095db7851c3a5f2b008f784a48bb462c80091c387c8485eb530089d2bff711ad1d0008915af286f46186007f42fa10ae671ea⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112103,0x8f30dc5c8e0182d008f3aafafa929f8e00000000000000000008b466a142b80c49008b7bdd7cdd95f8000000000000000000008325612a6d1393000856d72a9e11f937009935d792e65694300936196fca9d706e0097585a51a2db39a009179a6085dbe4eb00954aa79940b3809008f4170801b31ffd009305e978601a4c5008b9eeff1dc64e32008f0fcf596fcf0bb00870928d2fbf57440083c30f444f3f6f40075ab755f1028490⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111840,0x8b4cbfc1b0bbaa7000000000000000000000000000000000000877a77c9b76ee260000000000000000000000000000000000007f37ed30ac6ca2f0095460c8ed84c854008f73feeb37b550500936b7bcf9eab052008d8f0167fbfe44900915ef80354d359f008b5536ce628d3b0008f18066de1d7af50087b118f09f5b0b1008b205a29b3e68890081b4c3b8ae5cbad007b54da4473402b1006dc6598823f9689⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111952,0x91576cc9f3fca7a008b87a262d5c1a1a008f7d86d1e8fd2cc0089a1d5521611cbc008d6c0c5145f9ef800875de0cedf28946008b17b7144d08749008392d90b374c8c80085faa3d610cc8c4007b6c9348e89307c0071cb0a7c1b79ef500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113612,0x8327451c67670af008337725fdcbfd890083409b2bda00523007dbbf58f7aa6d63007f229b842de5243007f4464ef3be4e5b0071c27c083b58bc20077136ffbd9b54730077791106a974ae1008d60cc53a503ddc00878fcf7f99b4e1d008b7fa0d3ad91b1300859ef2effc2b47700895dff90b0bf485008346d8de483a18c0085ea9f7dac27037007f59bd3860dc5590081537de448c09d50077b52622720e5070000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116102,0x7f0ca60bb6d9427007f1a7ece235dcb000000000000000000007983dc2fcfcdc0f007b02941b551f98400000000000000000006d5352f343e1d6600731c05c13b3279000895474b51bb74c100837e3db498f7d640087696644fa316ff0081821549bf94c2900853fc30bd586980007f23ac712c2d7a00081b6c1d1ca536cd007b2a678f083817e007d4c257dfeee6ed0073c2c63c0b718e10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117934,0x79ec28701e1c99000000000000000000000000000000000000075874394092d624000000000000000000000000000000000000695de67c3b3fe68008539038e91b8a55007f5d0bf094b51270083470a24db2de14007d5aaa43fb78b5000811c7c2417a4d3d007b005bcd428f76e007d8327052eb074c0075f96994bd5aa4b0079344eaf5e60720006f538ad7b77de040000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119208,0x8117007b92c986b007b35a8b0076dbc1007f200c657893ef900792f6a40b49ec28007bec67ad37228110075b4f956b99c7c60079446c5f64b5cdf00717df189a5557ff0073e0aecd5863d820065a24c3da1b36980000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 61034199221420763428793680754558488931116006662394678765141598

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
