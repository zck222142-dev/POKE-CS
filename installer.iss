; Inno Setup script - builds Pokemon-Card-Scanner-Setup.exe from the PyInstaller output.
#define MyAppName "Pokemon Card Scanner"
#ifndef MyAppVersion
  #define MyAppVersion "0.1"
#endif
#define MyAppExe "Pokemon Card Scanner.exe"

[Setup]
; Its own id (not the MTG app's), so both apps can be installed side by side.
AppId={{3DC895B5-7DC8-4454-9D24-CA6CDC91BA43}
AppName={#MyAppName}
AppVersion={#MyAppVersion}
DefaultDirName={autopf}\{#MyAppName}
DefaultGroupName={#MyAppName}
DisableProgramGroupPage=yes
OutputDir=installer_output
OutputBaseFilename=Pokemon-Card-Scanner-Setup
Compression=lzma2
SolidCompression=yes
; No administrator prompt: installs just for the current Windows user.
PrivilegesRequired=lowest
WizardStyle=modern
UninstallDisplayIcon={app}\{#MyAppExe}
; Lets an update run over a running copy: it closes the app, upgrades it in place, reopens it.
CloseApplications=yes
RestartApplications=no

[Tasks]
Name: "desktopicon"; Description: "Create a desktop shortcut"; GroupDescription: "Shortcuts:"

[Files]
Source: "dist\{#MyAppName}\*"; DestDir: "{app}"; Flags: recursesubdirs createallsubdirs ignoreversion
Source: "README.md"; DestDir: "{app}"; Flags: ignoreversion

[Icons]
Name: "{group}\{#MyAppName}"; Filename: "{app}\{#MyAppExe}"
Name: "{group}\Read me"; Filename: "{app}\README.md"
Name: "{autodesktop}\{#MyAppName}"; Filename: "{app}\{#MyAppExe}"; Tasks: desktopicon

[Run]
Filename: "{app}\{#MyAppExe}"; Description: "Launch {#MyAppName}"; Flags: nowait postinstall skipifsilent
; After an in-app update (silent install) the app reopens by itself.
Filename: "{app}\{#MyAppExe}"; Flags: nowait; Check: WizardSilent
